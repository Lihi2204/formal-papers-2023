module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Final
public import Papers.arxiv_2301_08538.OrderBounds
public import Papers.arxiv_2301_08538.Preliminaries

/-!
# Infinitary Coinduction and Limit Continuity on Extended Integer Grids

This module formalizes the module-theoretic constructions and limit-continuity results of Section 3
("Adding infinitary points") of Hyry and Klemetti, *Finite presentation of finitely determined
modules* (`arXiv:2301.08538`), proved under standard Lean axioms.

Given a commutative ring $R$ and $n \in \mathbb{N}$, any $R\mathbb{Z}^n$-module $M$ extends by
coinduction (right Kan extension) along the full poset embedding
$\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ to an $R\overline{\mathbb{Z}}^n$-module
$\overline{M}$ (`coinduceExt`), characterized pointwise at every $c \in \overline{\mathbb{Z}}^n$ by
the inverse limit
$$\overline{M}(c) \cong \lim_{d \ge c,\, d \in \mathbb{Z}^n} M(d)$$
(`coinduceExtObjIsoLimit`). Because $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is fully
faithful, the counit $\mathrm{res}_{\mathbb{Z}^n}\overline{M} \to M$ is a natural isomorphism
(`resIntGridCoinduceIso`), coinduction is fully faithful, and $M \mapsto \overline{M}$ induces an
equivalence of categories onto its essential image (`coinduceEssImageEquiv`).

For any finite cartesian subset $S = S_1 \times \cdots \times S_n \subseteq \overline{\mathbb{Z}}^n$
and its infinitary closure $\overline{S}$, we establish the limit-continuity isomorphisms for the
order morphisms $\alpha_{\overline{S}} \colon \overline{\mathbb{Z}}^n \to \overline{S}$ and
$\beta_S \circ \alpha_{\overline{S}} \colon \overline{\mathbb{Z}}^n \to S$ (`limitAlphaCartIso`,
`limitBetaAlphaCartIso`, `limitExtModAlphaCartIso`, `limitExtModBetaAlphaCartIso`), together with
their functor-level coinduction isomorphisms (`coinduceResAlphaCartIso` and
`coinduceResBetaAlphaCartIso`) and encoding transfer equivalences.

## Main declarations

* `Papers.arxiv_2301_08538.intGridIncl`: The full order-embedding functor
  $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$, with `Full` and `Faithful` instances.
* `Papers.arxiv_2301_08538.coinduceExt`, `Papers.arxiv_2301_08538.resCoinduceAdjunction`:
  Coinduction $M \mapsto \overline{M}$ along $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$
  and its adjunction $\mathrm{res}_{\mathbb{Z}^n} \dashv \overline{(-)}$.
* `Papers.arxiv_2301_08538.resIntGridCoinduceIso`,
  `Papers.arxiv_2301_08538.coinduceExtObjIntIso`,
  `Papers.arxiv_2301_08538.coinduceEssImageEquiv`: Restriction isomorphism
  $\mathrm{res}_{\mathbb{Z}^n}\overline{M} \cong M$, pointwise integer-grid evaluation isomorphism
  $\overline{M}(d) \cong M(d)$, and categorical equivalence onto the essential image.
* `Papers.arxiv_2301_08538.intGridIci`, `Papers.arxiv_2301_08538.intGridIciProj`,
  `Papers.arxiv_2301_08538.intGridIciEquivStructuredArrow`,
  `Papers.arxiv_2301_08538.coinduceExtObjIsoLimit`: Indexing subposet
  $\{d \in \mathbb{Z}^n \mid c \le d\}$ and the pointwise limit formula
  $\overline{M}(c) \cong \lim_{d \ge c,\, d \in \mathbb{Z}^n} M(d)$.
* `Papers.arxiv_2301_08538.limitAlphaCartIso`,
  `Papers.arxiv_2301_08538.coinduceResAlphaCartIso`: Pointwise limit continuity
  $\lim_{d \ge c,\, d \in \mathbb{Z}^n} N(\alpha(d)) \cong N(\alpha(c))$ and the natural
  isomorphism $\overline{\mathrm{res}_{\mathbb{Z}^n}\mathrm{res}_{\alpha} N} \cong
  \mathrm{res}_{\alpha} N$.
* `Papers.arxiv_2301_08538.limitBetaAlphaCartIso`,
  `Papers.arxiv_2301_08538.coinduceResBetaAlphaCartIso`: Pointwise limit continuity
  $\lim_{d \ge c,\, d \in \mathbb{Z}^n} Q((\beta \circ \alpha)(d)) \cong Q((\beta \circ \alpha)(c))$
  and the natural isomorphism $\overline{\mathrm{res}_{\mathbb{Z}^n}\mathrm{res}_{\beta \circ
  \alpha} Q} \cong \mathrm{res}_{\beta \circ \alpha} Q$.
* `Papers.arxiv_2301_08538.limitExtModAlphaCartIso`,
  `Papers.arxiv_2301_08538.limitExtModBetaAlphaCartIso`: Limit continuity of $\alpha$ and
  $\beta \circ \alpha$ for ambient $R\overline{\mathbb{Z}}^n$-modules.

## Source correspondence

* Section 3, lines 332–337: `intGridIncl`, `coinduceExt`, `resCoinduceAdjunction`,
  `resIntGridCoinduceIso`, `coinduceExtObjIntIso`, `coinduceEssImageEquiv`, `intGridIci`,
  `intGridIciProj`, `coinduceExtObjIsoLimit`.
* Section 3, Proposition 3.5 (`\label{jatkuvuus}`, lines 462–512): `limitAlphaCartIso`,
  `coinduceResAlphaCartIso`, `limitBetaAlphaCartIso`, `coinduceResBetaAlphaCartIso`.
* Section 3, Corollary 3.6 (`\label{jatkuvuus_koro}`, lines 514–524): `limitExtModAlphaCartIso`,
  `limitExtModBetaAlphaCartIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Grid inclusion, coinduction $\overline{M}$, and equivalence onto the essential image -/

section Coinduction

/-- Canonical poset category structure on $\mathbb{Z}^n$, taking precedence over the product
category `CategoryTheory.pi` within `Papers.arxiv_2301_08538` so that poset functors and
`PartialOrder`-based module APIs agree definitionally. -/
@[instance_reducible]
scoped instance (priority := high) instSmallCategoryIntGrid (n : ℕ) :
    SmallCategory (IntGrid n) :=
  Preorder.smallCategory (IntGrid n)

/-- Canonical poset category structure on $\overline{\mathbb{Z}}^n$, taking precedence over the
product category `CategoryTheory.pi` within `Papers.arxiv_2301_08538` so that `alphaCartFunctor`,
`subposetIncl`, and `PartialOrder`-based module APIs agree definitionally. -/
@[instance_reducible]
scoped instance (priority := high) instSmallCategoryExtIntGrid (n : ℕ) :
    SmallCategory (ExtIntGrid n) :=
  Preorder.smallCategory (ExtIntGrid n)

/-- The canonical full order-embedding functor $\mathbb{Z}^n \hookrightarrow
\overline{\mathbb{Z}}^n$. -/
@[implicit_reducible]
def intGridIncl (n : ℕ) : IntGrid n ⥤ ExtIntGrid n :=
  (intToExtGrid n).monotone.functor

theorem intGridIncl_def (n : ℕ) : intGridIncl n = (intToExtGrid n).monotone.functor := rfl

@[simp, grind =]
theorem intGridIncl_obj (n : ℕ) (d : IntGrid n) :
    (intGridIncl n).obj d = intToExtGrid n d := rfl

@[simp, grind =]
theorem intGridIncl_map (n : ℕ) {c d : IntGrid n} (f : c ⟶ d) :
    (intGridIncl n).map f = homOfLE ((intToExtGrid n).monotone f.le) := rfl

/-- The inclusion functor $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is full. -/
instance instFullIntGridIncl (n : ℕ) : (intGridIncl n).Full where
  map_surjective f := ⟨homOfLE (intToExtGrid_le_iff.mp f.le), rfl⟩

/-- The inclusion functor $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is faithful. -/
instance instFaithfulIntGridIncl (n : ℕ) : (intGridIncl n).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Bundled full-faithfulness witness for `intGridIncl n`. -/
def fullyFaithfulIntGridIncl (n : ℕ) : (intGridIncl n).FullyFaithful where
  preimage f := homOfLE (intToExtGrid_le_iff.mp f.le)

/-- Coinduction $\overline{(-)} \colon R\mathbb{Z}^n\text{-}\mathbf{Mod} \to
R\overline{\mathbb{Z}}^n\text{-}\mathbf{Mod}$ along the inclusion
$\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$, defined as right Kan extension. -/
@[implicit_reducible]
noncomputable def coinduceExt (R : Type u) [CommRing R] (n : ℕ) :
    (IntGrid n ⥤ ModuleCat.{u} R) ⥤ (ExtIntGrid n ⥤ ModuleCat.{u} R) :=
  (intGridIncl n).ran

theorem coinduceExt_def (R : Type u) [CommRing R] (n : ℕ) :
    coinduceExt R n = (intGridIncl n).ran := rfl

/-- The adjunction $\mathrm{res}_{\mathbb{Z}^n} \dashv \overline{(-)}$ between restriction to
$\mathbb{Z}^n$ and coinduction to $\overline{\mathbb{Z}}^n$. -/
@[implicit_reducible]
noncomputable def resCoinduceAdjunction (R : Type u) [CommRing R] (n : ℕ) :
    resMod R (intGridIncl n) ⊣ coinduceExt R n :=
  (intGridIncl n).ranAdjunction (ModuleCat.{u} R)

theorem resCoinduceAdjunction_def (R : Type u) [CommRing R] (n : ℕ) :
    resCoinduceAdjunction R n = (intGridIncl n).ranAdjunction (ModuleCat.{u} R) := rfl

/-- Coinduction to $\overline{\mathbb{Z}}^n$ is a right adjoint. -/
instance instIsRightAdjointCoinduceExt (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceExt R n).IsRightAdjoint :=
  (resCoinduceAdjunction R n).isRightAdjoint

/-- Restriction along $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is a left adjoint (in
addition to being a right adjoint of left Kan induction). -/
instance instIsLeftAdjointResIntGrid (R : Type u) [CommRing R] (n : ℕ) :
    (resMod R (intGridIncl n)).IsLeftAdjoint :=
  (resCoinduceAdjunction R n).isLeftAdjoint

/-- Coinduction preserves zero morphisms. -/
instance instPreservesZeroMorphismsCoinduceExt (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceExt R n).PreservesZeroMorphisms where
  map_zero X Y := by
    apply ((resCoinduceAdjunction R n).homEquiv ((coinduceExt R n).obj X) Y).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    ext d : 2
    have hnat := congr_app ((resCoinduceAdjunction R n).counit.naturality (0 : X ⟶ Y)) d
    simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, comp_zero,
      NatTrans.comp_app, resMod_map_app, NatTrans.app_zero, zero_comp] at hnat ⊢
    exact hnat

/-- Coinduction sends zero $R\mathbb{Z}^n$-modules to zero $R\overline{\mathbb{Z}}^n$-modules. -/
theorem isZero_coinduceExt_obj {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} (hM : Limits.IsZero M) :
    Limits.IsZero ((coinduceExt R n).obj M) :=
  (coinduceExt R n).map_isZero hM

/-- Because $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is fully faithful, the counit of
$\mathrm{res}_{\mathbb{Z}^n} \dashv \overline{(-)}$ is a natural isomorphism. -/
instance instIsIsoResCoinduceAdjunctionCounit (R : Type u) [CommRing R] (n : ℕ) :
    IsIso (resCoinduceAdjunction R n).counit := by
  change IsIso ((intGridIncl n).ranAdjunction (ModuleCat.{u} R)).counit
  rw [Functor.ranAdjunction_counit]
  have : ∀ (F : IntGrid n ⥤ ModuleCat.{u} R) (X : IntGrid n),
      IsIso (((intGridIncl n).ranCounit.app F).app X) :=
    fun F X ↦
      ((intGridIncl n).isPointwiseRightKanExtensionRanCounit F
        ((intGridIncl n).obj X)).isIso_hom_app
  have : ∀ (F : IntGrid n ⥤ ModuleCat.{u} R), IsIso ((intGridIncl n).ranCounit.app F) :=
    fun F ↦ NatIso.isIso_of_isIso_app ((intGridIncl n).ranCounit.app F)
  exact NatIso.isIso_of_isIso_app (intGridIncl n).ranCounit

/-- Coinduction along $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is fully faithful. -/
noncomputable def fullyFaithfulCoinduceExt (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceExt R n).FullyFaithful :=
  Adjunction.fullyFaithfulROfIsIsoCounit (resCoinduceAdjunction R n)

/-- Coinduction along $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is full. -/
instance instFullCoinduceExt (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceExt R n).Full :=
  (fullyFaithfulCoinduceExt R n).full

/-- Coinduction along $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$ is faithful. -/
instance instFaithfulCoinduceExt (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceExt R n).Faithful :=
  (fullyFaithfulCoinduceExt R n).faithful

/-- Natural isomorphism $\mathrm{res}_{\mathbb{Z}^n}\overline{M} \cong M$ witnessing that
coinduction extends $M$ from $\mathbb{Z}^n$ to $\overline{\mathbb{Z}}^n$. -/
noncomputable def resIntGridCoinduceIso {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    (resMod R (intGridIncl n)).obj ((coinduceExt R n).obj M) ≅ M :=
  (asIso (resCoinduceAdjunction R n).counit).app M

theorem resIntGridCoinduceIso_hom {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    (resIntGridCoinduceIso M).hom = (resCoinduceAdjunction R n).counit.app M := rfl

/-- Naturality of the counit isomorphism `(resIntGridCoinduceIso M).hom` in `M`. -/
@[reassoc]
theorem resIntGridCoinduceIso_hom_naturality {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (φ : M₁ ⟶ M₂) :
    (resMod R (intGridIncl n)).map ((coinduceExt R n).map φ) ≫ (resIntGridCoinduceIso M₂).hom =
      (resIntGridCoinduceIso M₁).hom ≫ φ :=
  (resCoinduceAdjunction R n).counit.naturality φ

/-- Naturality of the inverse counit isomorphism `(resIntGridCoinduceIso M).inv` in `M`. -/
@[reassoc]
theorem resIntGridCoinduceIso_inv_naturality {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (φ : M₁ ⟶ M₂) :
    φ ≫ (resIntGridCoinduceIso M₂).inv =
      (resIntGridCoinduceIso M₁).inv ≫
        (resMod R (intGridIncl n)).map ((coinduceExt R n).map φ) := by
  rw [← cancel_mono (resIntGridCoinduceIso M₂).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, resIntGridCoinduceIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Pointwise triangle identity for `resCoinduceAdjunction` at an integer grid point `d`. -/
@[reassoc]
theorem unit_app_app_resIntGridCoinduceIso_hom_app {R : Type u} [CommRing R] {n : ℕ}
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (d : IntGrid n) :
    ((resCoinduceAdjunction R n).unit.app N).app (intToExtGrid n d) ≫
      ((resIntGridCoinduceIso ((resMod R (intGridIncl n)).obj N)).hom).app d =
      𝟙 (N.obj (intToExtGrid n d)) := by
  change ((resCoinduceAdjunction R n).unit.app N).app ((intGridIncl n).obj d) ≫
    (((resCoinduceAdjunction R n).counit).app ((intGridIncl n) ⋙ N)).app d = _
  rw [resCoinduceAdjunction_def, Functor.ranAdjunction_counit]
  exact (intGridIncl n).ranCounit_app_app_ranAdjunction_unit_app_app N d

/-- Pointwise evaluation isomorphism $\overline{M}(d) \cong M(d)$ at an integer grid point
$d \in \mathbb{Z}^n$. -/
noncomputable def coinduceExtObjIntIso {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (d : IntGrid n) :
    ((coinduceExt R n).obj M).obj (intToExtGrid n d) ≅ M.obj d :=
  (resIntGridCoinduceIso M).app d

theorem coinduceExtObjIntIso_def {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (d : IntGrid n) :
    coinduceExtObjIntIso M d = (resIntGridCoinduceIso M).app d := rfl

theorem coinduceExtObjIntIso_hom {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (d : IntGrid n) :
    (coinduceExtObjIntIso M d).hom = ((resCoinduceAdjunction R n).counit.app M).app d := rfl

/-- Naturality of `coinduceExtObjIntIso` in $d \in \mathbb{Z}^n$ (forward direction). -/
@[reassoc]
theorem coinduceExtObjIntIso_hom_naturality {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) {d₁ d₂ : IntGrid n} (f : d₁ ⟶ d₂) :
    ((coinduceExt R n).obj M).map ((intGridIncl n).map f) ≫ (coinduceExtObjIntIso M d₂).hom =
      (coinduceExtObjIntIso M d₁).hom ≫ M.map f :=
  (resIntGridCoinduceIso M).hom.naturality f

/-- Naturality of `coinduceExtObjIntIso` in $d \in \mathbb{Z}^n$ (inverse direction). -/
@[reassoc]
theorem coinduceExtObjIntIso_inv_naturality {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) {d₁ d₂ : IntGrid n} (f : d₁ ⟶ d₂) :
    M.map f ≫ (coinduceExtObjIntIso M d₂).inv =
      (coinduceExtObjIntIso M d₁).inv ≫ ((coinduceExt R n).obj M).map ((intGridIncl n).map f) :=
  (resIntGridCoinduceIso M).inv.naturality f

/-- Monotonicity of `intToExtGrid n` stated directly as an inequality (avoiding the semireducible
`Monotone` wrapper in category-theoretic rewrites). -/
theorem intToExtGrid_le_of_le {n : ℕ} {d₁ d₂ : IntGrid n} (h : d₁ ≤ d₂) :
    intToExtGrid n d₁ ≤ intToExtGrid n d₂ :=
  (intToExtGrid n).monotone h

/-- Order-morphism naturality of `coinduceExtObjIntIso` along $d_1 \le d_2$ in $\mathbb{Z}^n$. -/
@[reassoc]
theorem coinduceExtObjIntIso_hom_naturality_of_le {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) {d₁ d₂ : IntGrid n} (h : d₁ ≤ d₂) :
    ((coinduceExt R n).obj M).map (homOfLE (intToExtGrid_le_of_le h)) ≫
      (coinduceExtObjIntIso M d₂).hom =
      (coinduceExtObjIntIso M d₁).hom ≫ M.map (homOfLE h) :=
  coinduceExtObjIntIso_hom_naturality M (homOfLE h)

/-- Inverse order-morphism naturality of `coinduceExtObjIntIso` along $d_1 \le d_2$ in
$\mathbb{Z}^n$. -/
@[reassoc]
theorem coinduceExtObjIntIso_inv_naturality_of_le {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) {d₁ d₂ : IntGrid n} (h : d₁ ≤ d₂) :
    M.map (homOfLE h) ≫ (coinduceExtObjIntIso M d₂).inv =
      (coinduceExtObjIntIso M d₁).inv ≫
        ((coinduceExt R n).obj M).map (homOfLE (intToExtGrid_le_of_le h)) :=
  coinduceExtObjIntIso_inv_naturality M (homOfLE h)

/-- Naturality of `coinduceExtObjIntIso` with respect to morphisms of $R\mathbb{Z}^n$-modules. -/
@[reassoc (attr := simp)]
theorem coinduceExt_map_app_coinduceExtObjIntIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (φ : M₁ ⟶ M₂) (d : IntGrid n) :
    ((coinduceExt R n).map φ).app (intToExtGrid n d) ≫ (coinduceExtObjIntIso M₂ d).hom =
      (coinduceExtObjIntIso M₁ d).hom ≫ φ.app d :=
  congr_app (resIntGridCoinduceIso_hom_naturality φ) d

@[reassoc (attr := simp)]
theorem coinduceExtObjIntIso_inv_coinduceExt_map_app {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (φ : M₁ ⟶ M₂) (d : IntGrid n) :
    φ.app d ≫ (coinduceExtObjIntIso M₂ d).inv =
      (coinduceExtObjIntIso M₁ d).inv ≫ ((coinduceExt R n).map φ).app (intToExtGrid n d) :=
  congr_app (resIntGridCoinduceIso_inv_naturality φ) d

/-- Corestriction of coinduction $M \mapsto \overline{M}$ to its essential image is an equivalence
of categories. -/
instance instIsEquivalenceCoinduceToEssImage (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceExt R n).toEssImage.IsEquivalence where

/-- Equivalence of categories between $R\mathbb{Z}^n\text{-}\mathbf{Mod}$ and the essential image
of $M \mapsto \overline{M}$ in $R\overline{\mathbb{Z}}^n\text{-}\mathbf{Mod}$. -/
noncomputable def coinduceEssImageEquiv (R : Type u) [CommRing R] (n : ℕ) :
    (IntGrid n ⥤ ModuleCat.{u} R) ≌ (coinduceExt R n).EssImageSubcategory :=
  (coinduceExt R n).toEssImage.asEquivalence

@[simp]
theorem coinduceEssImageEquiv_functor (R : Type u) [CommRing R] (n : ℕ) :
    (coinduceEssImageEquiv R n).functor = (coinduceExt R n).toEssImage := rfl

/-- An $R\overline{\mathbb{Z}}^n$-module $N$ lies in the essential image of coinduction if and only
if the adjunction unit $N \to \overline{\mathrm{res}_{\mathbb{Z}^n} N}$ is an isomorphism. -/
theorem mem_coinduceExt_essImage_iff {R : Type u} [CommRing R] {n : ℕ}
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).essImage N ↔ IsIso ((resCoinduceAdjunction R n).unit.app N) :=
  (Adjunction.isIso_unit_app_iff_mem_essImage (resCoinduceAdjunction R n)).symm

/-- Any $R\overline{\mathbb{Z}}^n$-module $N$ in the essential image of coinduction is naturally
isomorphic to $\overline{\mathrm{res}_{\mathbb{Z}^n} N}$. -/
noncomputable def isoCoinduceResOfMemEssImage {R : Type u} [CommRing R] {n : ℕ}
    {N : ExtIntGrid n ⥤ ModuleCat.{u} R} (hN : (coinduceExt R n).essImage N) :
    (coinduceExt R n).obj ((resMod R (intGridIncl n)).obj N) ≅ N :=
  have : IsIso ((resCoinduceAdjunction R n).unit.app N) :=
    (mem_coinduceExt_essImage_iff N).mp hN
  (asIso ((resCoinduceAdjunction R n).unit.app N)).symm

end Coinduction

/-! ### Pointwise limit formula $\overline{M}(c) \cong \lim_{d \ge c,\, d \in \mathbb{Z}^n} M(d)$ -/

section PointwiseLimit

/-- The indexing subposet $\{d \in \mathbb{Z}^n \mid c \le d\}$ of integer grid points lying above
$c \in \overline{\mathbb{Z}}^n$. -/
abbrev intGridIci {n : ℕ} (c : ExtIntGrid n) : Type :=
  {d : IntGrid n // c ≤ intToExtGrid n d}

/-- Every $c \in \overline{\mathbb{Z}}^n$ lies below some integer grid point $d \in \mathbb{Z}^n$.
-/
theorem intGridIci_nonempty {n : ℕ} (c : ExtIntGrid n) : Nonempty (intGridIci c) := by
  refine ⟨⟨fun i ↦ (c i).unbotD 0, fun i ↦ ?_⟩⟩
  rw [intToExtGrid_apply]
  cases c i with
  | bot => exact bot_le
  | coe z => exact le_rfl

/-- Coordinatewise minimum of two integer grid points above $c$ remains above $c$. -/
theorem inf_mem_intGridIci {n : ℕ} {c : ExtIntGrid n} {d₁ d₂ : IntGrid n}
    (hd₁ : c ≤ intToExtGrid n d₁) (hd₂ : c ≤ intToExtGrid n d₂) :
    c ≤ intToExtGrid n (fun i ↦ min (d₁ i) (d₂ i)) := fun i ↦ by
  cases hci : c i with
  | bot => exact bot_le
  | coe z =>
    have h₁ : z ≤ d₁ i := WithBot.coe_le_coe.mp (hci ▸ hd₁ i)
    have h₂ : z ≤ d₂ i := WithBot.coe_le_coe.mp (hci ▸ hd₂ i)
    exact WithBot.coe_le_coe.mpr (le_min h₁ h₂)

/-- The forgetful monotone functor $\{d \in \mathbb{Z}^n \mid c \le d\} \to \mathbb{Z}^n$. -/
@[implicit_reducible]
def intGridIciProj {n : ℕ} (c : ExtIntGrid n) : intGridIci c ⥤ IntGrid n :=
  Monotone.functor (f := (Subtype.val : intGridIci c → IntGrid n)) fun _ _ h ↦ h

theorem intGridIciProj_def {n : ℕ} (c : ExtIntGrid n) :
    intGridIciProj c =
      Monotone.functor (f := (Subtype.val : intGridIci c → IntGrid n)) (fun _ _ h ↦ h) := rfl

@[simp, grind =]
theorem intGridIciProj_obj {n : ℕ} (c : ExtIntGrid n) (d : intGridIci c) :
    (intGridIciProj c).obj d = d.1 := rfl

@[simp, grind =]
theorem intGridIciProj_map {n : ℕ} (c : ExtIntGrid n) {d₁ d₂ : intGridIci c} (f : d₁ ⟶ d₂) :
    (intGridIciProj c).map f = homOfLE f.le := rfl

/-- Monotone inclusion functor $\{d \in \mathbb{Z}^n \mid c_2 \le d\} \to
\{d \in \mathbb{Z}^n \mid c_1 \le d\}$ induced by $c_1 \le c_2$ in $\overline{\mathbb{Z}}^n$. -/
@[implicit_reducible]
def intGridIciInclOfLE {n : ℕ} {c₁ c₂ : ExtIntGrid n} (h : c₁ ≤ c₂) :
    intGridIci c₂ ⥤ intGridIci c₁ :=
  Monotone.functor (f := fun d : intGridIci c₂ ↦ (⟨d.1, h.trans d.2⟩ : intGridIci c₁))
    fun _ _ hle ↦ hle

@[simp, grind =]
theorem intGridIciInclOfLE_obj {n : ℕ} {c₁ c₂ : ExtIntGrid n} (h : c₁ ≤ c₂) (d : intGridIci c₂) :
    (intGridIciInclOfLE h).obj d = ⟨d.1, h.trans d.2⟩ := rfl

@[simp, grind =]
theorem intGridIciInclOfLE_map {n : ℕ} {c₁ c₂ : ExtIntGrid n} (h : c₁ ≤ c₂)
    {d₁ d₂ : intGridIci c₂} (f : d₁ ⟶ d₂) :
    (intGridIciInclOfLE h).map f = homOfLE f.le := rfl

/-- Categorical equivalence between the subposet $\{d \in \mathbb{Z}^n \mid c \le d\}$ and the
comma category `StructuredArrow c (intGridIncl n)`. -/
@[implicit_reducible]
def intGridIciEquivStructuredArrow {n : ℕ} (c : ExtIntGrid n) :
    intGridIci c ≌ StructuredArrow c (intGridIncl n) where
  functor :=
    { obj := fun d ↦ StructuredArrow.mk (Y := d.1) (homOfLE d.2)
      map := fun f ↦ StructuredArrow.homMk (homOfLE f.le) }
  inverse :=
    { obj := fun g ↦ ⟨g.right, g.hom.le⟩
      map := fun φ ↦ homOfLE φ.right.le }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun g ↦ StructuredArrow.isoMk (Iso.refl g.right))
    (fun _ ↦ by ext; exact Subsingleton.elim _ _)

@[simp]
theorem intGridIciEquivStructuredArrow_functor_obj {n : ℕ} (c : ExtIntGrid n) (d : intGridIci c) :
    (intGridIciEquivStructuredArrow c).functor.obj d =
      StructuredArrow.mk (Y := d.1) (homOfLE d.2) := rfl

@[simp]
theorem intGridIciEquivStructuredArrow_inverse_obj {n : ℕ} (c : ExtIntGrid n)
    (g : StructuredArrow c (intGridIncl n)) :
    (intGridIciEquivStructuredArrow c).inverse.obj g = ⟨g.right, g.hom.le⟩ := rfl

/-- Pointwise limit formula $\overline{M}(c) \cong \lim_{d \ge c,\, d \in \mathbb{Z}^n} M(d)$ for
the coinduced $R\overline{\mathbb{Z}}^n$-module $\overline{M}$ at any $c \in
\overline{\mathbb{Z}}^n$. -/
noncomputable def coinduceExtObjIsoLimit {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    ((coinduceExt R n).obj M).obj c ≅ limit (intGridIciProj c ⋙ M) :=
  have : (intGridIciEquivStructuredArrow c).functor.Initial :=
    Functor.initial_of_adjunction (intGridIciEquivStructuredArrow c).toAdjunction
  (intGridIncl n).ranObjObjIsoLimit M c ≪≫
    (Functor.Initial.limitIso (intGridIciEquivStructuredArrow c).functor
      (StructuredArrow.proj c (intGridIncl n) ⋙ M)).symm

@[reassoc (attr := simp)]
theorem coinduceExtObjIsoLimit_hom_π {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (coinduceExtObjIsoLimit M c).hom ≫ limit.π (intGridIciProj c ⋙ M) d =
      ((coinduceExt R n).obj M).map (homOfLE d.2) ≫
        ((resCoinduceAdjunction R n).counit.app M).app d.1 := by
  have : (intGridIciEquivStructuredArrow c).functor.Initial :=
    Functor.initial_of_adjunction (intGridIciEquivStructuredArrow c).toAdjunction
  rw [coinduceExtObjIsoLimit, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Functor.Initial.limitIso_inv]
  change ((intGridIncl n).ranObjObjIsoLimit M c).hom ≫
      limit.pre (StructuredArrow.proj c (intGridIncl n) ⋙ M)
        (intGridIciEquivStructuredArrow c).functor ≫
      limit.π ((intGridIciEquivStructuredArrow c).functor ⋙
        StructuredArrow.proj c (intGridIncl n) ⋙ M) d = _
  rw [limit.pre_π, Functor.ranObjObjIsoLimit_hom_π, resCoinduceAdjunction_def,
    Functor.ranAdjunction_counit]
  rfl

@[reassoc (attr := simp)]
theorem coinduceExtObjIsoLimit_inv_π {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (coinduceExtObjIsoLimit M c).inv ≫
      ((coinduceExt R n).obj M).map (homOfLE d.2) ≫
      ((resCoinduceAdjunction R n).counit.app M).app d.1 =
      limit.π (intGridIciProj c ⋙ M) d := by
  rw [← coinduceExtObjIsoLimit_hom_π, Iso.inv_hom_id_assoc]

/-- Projection compatibility of `coinduceExtObjIsoLimit` expressed in terms of
`coinduceExtObjIntIso`. -/
@[reassoc]
theorem coinduceExtObjIsoLimit_hom_π_eq_coinduceExtObjIntIso {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (coinduceExtObjIsoLimit M c).hom ≫ limit.π (intGridIciProj c ⋙ M) d =
      ((coinduceExt R n).obj M).map (homOfLE d.2) ≫ (coinduceExtObjIntIso M d.1).hom :=
  coinduceExtObjIsoLimit_hom_π M c d

/-- Transition maps of $\overline{M}$ along $c_1 \le c_2$ correspond under `coinduceExtObjIsoLimit`
to restriction of limits along `intGridIciInclOfLE`. -/
@[reassoc]
theorem coinduceExtObjIsoLimit_hom_pre {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) {c₁ c₂ : ExtIntGrid n} (h : c₁ ≤ c₂) :
    (coinduceExtObjIsoLimit M c₁).hom ≫ limit.pre (intGridIciProj c₁ ⋙ M) (intGridIciInclOfLE h) =
      ((coinduceExt R n).obj M).map (homOfLE h) ≫ (coinduceExtObjIsoLimit M c₂).hom := by
  refine limit.hom_ext fun d ↦ ?_
  rw [Category.assoc, limit.pre_π, coinduceExtObjIsoLimit_hom_π]
  change _ = ((coinduceExt R n).obj M).map (homOfLE h) ≫
    ((coinduceExtObjIsoLimit M c₂).hom ≫ limit.π (intGridIciProj c₂ ⋙ M) d)
  rw [coinduceExtObjIsoLimit_hom_π, ← Functor.map_comp_assoc]
  rfl

/-- Naturality of `coinduceExtObjIsoLimit` with respect to morphisms of $R\mathbb{Z}^n$-modules. -/
@[reassoc]
theorem coinduceExt_map_app_coinduceExtObjIsoLimit_hom {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (φ : M₁ ⟶ M₂) (c : ExtIntGrid n) :
    ((coinduceExt R n).map φ).app c ≫ (coinduceExtObjIsoLimit M₂ c).hom =
      (coinduceExtObjIsoLimit M₁ c).hom ≫ limMap (Functor.whiskerLeft (intGridIciProj c) φ) := by
  refine limit.hom_ext fun d ↦ ?_
  rw [Category.assoc, coinduceExtObjIsoLimit_hom_π, Category.assoc, limMap_π,
    coinduceExtObjIsoLimit_hom_π_assoc, Functor.whiskerLeft_app]
  have hnat := (((coinduceExt R n).map φ).naturality (homOfLE d.2)).symm
  rw [reassoc_of% hnat]
  congr 1
  exact congr_app (resIntGridCoinduceIso_hom_naturality φ) d.1

/-- At $c = \mathrm{intToExtGrid}\,n\,d$, projecting the limit at the initial element
$\langle d, \mathrm{le\_rfl}\rangle$ recovers `coinduceExtObjIntIso M d`. -/
@[reassoc]
theorem coinduceExtObjIsoLimit_hom_π_self {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) (d : IntGrid n) :
    (coinduceExtObjIsoLimit M (intToExtGrid n d)).hom ≫
      limit.π (intGridIciProj (intToExtGrid n d) ⋙ M) ⟨d, le_rfl⟩ =
      (coinduceExtObjIntIso M d).hom := by
  rw [coinduceExtObjIsoLimit_hom_π, Subsingleton.elim (homOfLE le_rfl) (𝟙 _),
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end PointwiseLimit

/-! ### Limit continuity of $\alpha_{\overline{S}}$ and natural coinduction isomorphism -/

section AlphaContinuity

/-- Monotonicity of `alphaCart S hS` stated directly as an inequality. -/
theorem alphaCart_le_of_le {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {c₁ c₂ : ExtIntGrid n} (h : c₁ ≤ c₂) :
    alphaCart S hS c₁ ≤ alphaCart S hS c₂ :=
  (alphaCart S hS).monotone h

/-- Monotonicity of `betaCart S hS hne` stated directly as an inequality. -/
theorem betaCart_le_of_le {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) {c₁ c₂ : ↥(extCartSet S)} (h : c₁ ≤ c₂) :
    betaCart S hS hne c₁ ≤ betaCart S hS hne c₂ :=
  (betaCart S hS hne).monotone h

/-- General cone over `K ⋙ N` with apex `N.obj p₀` associated to a functor `K : J ⥤ P` into a
poset `P` and a lower bound `p₀ ≤ K.obj j` for all `j : J`. -/
@[implicit_reducible]
def posetLowerBoundCone {J P H : Type*} [Category* J] [PartialOrder P] [Category* H]
    (K : J ⥤ P) (N : P ⥤ H) (p₀ : P) (hp₀ : ∀ j : J, p₀ ≤ K.obj j) :
    Cone (K ⋙ N) where
  pt := N.obj p₀
  π :=
    { app := fun j ↦ N.map (homOfLE (hp₀ j))
      naturality := fun j₁ j₂ f ↦ by
        dsimp
        rw [Category.id_comp, ← Functor.map_comp]
        congr 1 }

/-- General limit criterion for `posetLowerBoundCone`: if `j₀ : J` achieves the lower bound
`K.obj j₀ = p₀` and every `j : J` admits a common predecessor `jMin j` mapping to both `j₀` and
`j`, then `posetLowerBoundCone K N p₀ hp₀` is a limit cone. -/
def isLimitPosetLowerBoundCone {J P H : Type*} [Category* J] [PartialOrder P] [Category* H]
    (K : J ⥤ P) (N : P ⥤ H) (p₀ : P) (hp₀ : ∀ j : J, p₀ ≤ K.obj j)
    (j₀ : J) (hj₀ : K.obj j₀ = p₀)
    (jMin : J → J) (u₀ : ∀ j : J, jMin j ⟶ j₀) (u₁ : ∀ j : J, jMin j ⟶ j) :
    IsLimit (posetLowerBoundCone K N p₀ hp₀) where
  lift s := s.π.app j₀ ≫ eqToHom (congrArg N.obj hj₀)
  fac s j := by
    have hjm : K.obj (jMin j) = p₀ :=
      le_antisymm ((K.map (u₀ j)).le.trans hj₀.le) (hp₀ (jMin j))
    have hw₀ : s.π.app (jMin j) ≫ N.map (K.map (u₀ j)) = s.π.app j₀ := s.w (u₀ j)
    have hw₁ : s.π.app (jMin j) ≫ N.map (K.map (u₁ j)) = s.π.app j := s.w (u₁ j)
    have hmap₀ : N.map (K.map (u₀ j)) ≫ eqToHom (congrArg N.obj hj₀) =
        eqToHom (congrArg N.obj hjm) := by
      rw [← eqToHom_map N hj₀, ← Functor.map_comp, ← eqToHom_map N hjm]
      exact congrArg N.map (Subsingleton.elim _ _)
    have hmap₁ : eqToHom (congrArg N.obj hjm) ≫ N.map (homOfLE (hp₀ j)) =
        N.map (K.map (u₁ j)) := by
      rw [← eqToHom_map N hjm, ← Functor.map_comp]
      exact congrArg N.map (Subsingleton.elim _ _)
    change (s.π.app j₀ ≫ eqToHom (congrArg N.obj hj₀)) ≫ N.map (homOfLE (hp₀ j)) = s.π.app j
    rw [← hw₀]
    simp only [Category.assoc, reassoc_of% hmap₀, hmap₁, hw₁]
  uniq s m hm := by
    have hm₀ : m ≫ N.map (homOfLE (hp₀ j₀)) = s.π.app j₀ := hm j₀
    have hmap : N.map (homOfLE (hp₀ j₀)) ≫ eqToHom (congrArg N.obj hj₀) = 𝟙 (N.obj p₀) := by
      rw [← eqToHom_map N hj₀, ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact congrArg N.map (Subsingleton.elim _ _)
    exact hm₀.symm ▸
      ((Category.assoc m _ _).trans ((congrArg (m ≫ ·) hmap).trans (Category.comp_id m))).symm

/-- Limiting cone over $d \mapsto N(\alpha_{\overline{S}}(d))$ ($d \in \mathbb{Z}^n,\, c \le d$)
with apex $N(\alpha_{\overline{S}}(c))$. -/
@[implicit_reducible]
noncomputable def alphaCartCone {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    Cone ((intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) ⋙ N) :=
  posetLowerBoundCone (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) N
    (alphaCart S hS c) (fun d ↦ alphaCart_le_of_le hS d.2)

/-- `alphaCartCone hS N c` is a limit cone, proved via integer-grid stabilization above $c$. -/
noncomputable def isLimitAlphaCartCone {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    IsLimit (alphaCartCone hS N c) :=
  let c' : IntGrid n := (exists_intGrid_ge_alphaCart_eq hS c).choose
  let hcc' : c ≤ intToExtGrid n c' := (exists_intGrid_ge_alphaCart_eq hS c).choose_spec.1
  let hαc' : alphaCart S hS (intToExtGrid n c') = alphaCart S hS c :=
    (exists_intGrid_ge_alphaCart_eq hS c).choose_spec.2
  isLimitPosetLowerBoundCone (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) N
    (alphaCart S hS c) (fun d ↦ alphaCart_le_of_le hS d.2)
    ⟨c', hcc'⟩ hαc'
    (fun d ↦ ⟨fun i ↦ min (c' i) (d.1 i), inf_mem_intGridIci hcc' d.2⟩)
    (fun d ↦ homOfLE fun i ↦ min_le_left (c' i) (d.1 i))
    (fun d ↦ homOfLE fun i ↦ min_le_right (c' i) (d.1 i))

/-- Limit continuity of $\alpha_{\overline{S}}$ for $R\overline{S}$-modules: for any finite
cartesian subset $S \subseteq \overline{\mathbb{Z}}^n$, $R\overline{S}$-module $N$, and
$c \in \overline{\mathbb{Z}}^n$,
$$\lim_{d \ge c,\, d \in \mathbb{Z}^n} N(\alpha_{\overline{S}}(d)) \cong
N(\alpha_{\overline{S}}(c)).$$ -/
noncomputable def limitAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limit (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙ N) ≅
      N.obj (alphaCart S hS c) :=
  (limit.isLimit _).conePointUniqueUpToIso (isLimitAlphaCartCone hS N c)

@[reassoc (attr := simp)]
theorem limitAlphaCartIso_inv_π {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (limitAlphaCartIso hS N c).inv ≫
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙ N) d =
      N.map (homOfLE (alphaCart_le_of_le hS d.2)) :=
  limit.conePointUniqueUpToIso_inv_comp (isLimitAlphaCartCone hS N c) d

/-- Explicit evaluation of `(limitAlphaCartIso hS N c).hom` at any stabilizing integer grid point
$c' \in \mathbb{Z}^n$ with $c \le c'$ and $\alpha_{\overline{S}}(c') = \alpha_{\overline{S}}(c)$. -/
theorem limitAlphaCartIso_hom_eq_of_alphaCart_eq {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) {c : ExtIntGrid n} {c' : IntGrid n}
    (hcc' : c ≤ intToExtGrid n c')
    (hαc' : alphaCart S hS (intToExtGrid n c') = alphaCart S hS c) :
    (limitAlphaCartIso hS N c).hom =
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙ N) ⟨c', hcc'⟩ ≫
        eqToHom (congrArg N.obj hαc') := by
  apply (cancel_epi (limitAlphaCartIso hS N c).inv).mp
  rw [Iso.inv_hom_id, limitAlphaCartIso_inv_π_assoc]
  have hmap :
      N.map (homOfLE (alphaCart_le_of_le hS hcc')) ≫
        eqToHom (congrArg N.obj hαc') = 𝟙 (N.obj (alphaCart S hS c)) := by
    rw [← eqToHom_map N hαc', ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg N.map (Subsingleton.elim _ _)
  exact hmap.symm

/-- Naturality of `limitAlphaCartIso` with respect to morphisms of $R\overline{S}$-modules. -/
@[reassoc]
theorem limMap_limitAlphaCartIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {N₁ N₂ : ↥(extCartSet S) ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) (c : ExtIntGrid n) :
    limMap (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) φ) ≫
      (limitAlphaCartIso hS N₂ c).hom =
      (limitAlphaCartIso hS N₁ c).hom ≫ φ.app (alphaCart S hS c) := by
  apply (cancel_epi (limitAlphaCartIso hS N₁ c).inv).mp
  apply (cancel_mono (limitAlphaCartIso hS N₂ c).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  refine limit.hom_ext fun d ↦ ?_
  have hπ :
      limMap (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) φ) ≫
        limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙ N₂) d =
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙ N₁) d ≫
        φ.app ((intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS).obj d) :=
    limMap_π (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) φ) d
  rw [Category.assoc, hπ, limitAlphaCartIso_inv_π_assoc, Category.assoc, limitAlphaCartIso_inv_π]
  exact φ.naturality (homOfLE (alphaCart_le_of_le hS d.2))

@[reassoc]
theorem limitAlphaCartIso_inv_limMap {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {N₁ N₂ : ↥(extCartSet S) ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) (c : ExtIntGrid n) :
    (limitAlphaCartIso hS N₁ c).inv ≫
      limMap (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS) φ) =
      φ.app (alphaCart S hS c) ≫ (limitAlphaCartIso hS N₂ c).inv := by
  apply (cancel_mono (limitAlphaCartIso hS N₂ c).hom).mp
  rw [Category.assoc, limMap_limitAlphaCartIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- For any $R\overline{S}$-module $N$, $\mathrm{res}_{\alpha_{\overline{S}}} N$ is a pointwise
right Kan extension of its restriction to $\mathbb{Z}^n$ along $\mathbb{Z}^n \hookrightarrow
\overline{\mathbb{Z}}^n$. -/
noncomputable def isPointwiseRightKanExtensionResAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) :
    (Functor.RightExtension.mk ((resMod R (alphaCartFunctor S hS)).obj N)
      (𝟙 (intGridIncl n ⋙
        (resMod R (alphaCartFunctor S hS)).obj N))).IsPointwiseRightKanExtension :=
  fun c ↦
    IsLimit.ofWhiskerEquivalence (intGridIciEquivStructuredArrow c)
      (IsLimit.ofIsoLimit (isLimitAlphaCartCone hS N c)
        (Cone.ext (eqToIso (rfl : (alphaCartCone hS N c).pt = _)) fun d ↦ by
          have hid₁ := Category.id_comp
            (((resMod R (alphaCartFunctor S hS)).obj N).map (homOfLE d.2) ≫
              𝟙 (((resMod R (alphaCartFunctor S hS)).obj N).obj (intToExtGrid n d.1)))
          have hid₂ := Category.comp_id
            (((resMod R (alphaCartFunctor S hS)).obj N).map (homOfLE d.2))
          exact (hid₁.trans hid₂).symm))

/-- The adjunction unit of $\mathrm{res}_{\mathbb{Z}^n} \dashv \overline{(-)}$ is an isomorphism on
every module pulled back along $\alpha_{\overline{S}}$. -/
instance instIsIsoUnitResAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) :
    IsIso ((resCoinduceAdjunction R n).unit.app ((resMod R (alphaCartFunctor S hS)).obj N)) := by
  change IsIso (((intGridIncl n).ranAdjunction (ModuleCat.{u} R)).unit.app
    ((resMod R (alphaCartFunctor S hS)).obj N))
  rw [Functor.isIso_ranAdjunction_unit_app_iff]
  exact (isPointwiseRightKanExtensionResAlphaCart hS N).isRightKanExtension

/-- Natural isomorphism of $R\overline{\mathbb{Z}}^n$-modules
$$\overline{\mathrm{res}_{\mathbb{Z}^n}(\mathrm{res}_{\alpha_{\overline{S}}} N)} \cong
\mathrm{res}_{\alpha_{\overline{S}}} N.$$ -/
noncomputable def coinduceResAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).obj
      ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N)) ≅
      (resMod R (alphaCartFunctor S hS)).obj N :=
  (asIso ((resCoinduceAdjunction R n).unit.app ((resMod R (alphaCartFunctor S hS)).obj N))).symm

theorem coinduceResAlphaCartIso_inv {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) :
    (coinduceResAlphaCartIso hS N).inv =
      (resCoinduceAdjunction R n).unit.app ((resMod R (alphaCartFunctor S hS)).obj N) := rfl

/-- Naturality of `coinduceResAlphaCartIso` in $N$ (inverse direction). -/
@[reassoc]
theorem coinduceResAlphaCartIso_inv_naturality {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {N₁ N₂ : ↥(extCartSet S) ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) :
    (resMod R (alphaCartFunctor S hS)).map φ ≫ (coinduceResAlphaCartIso hS N₂).inv =
      (coinduceResAlphaCartIso hS N₁).inv ≫
        (coinduceExt R n).map
          ((resMod R (intGridIncl n)).map ((resMod R (alphaCartFunctor S hS)).map φ)) :=
  (resCoinduceAdjunction R n).unit.naturality ((resMod R (alphaCartFunctor S hS)).map φ)

/-- Naturality of `coinduceResAlphaCartIso` in $N$ (forward direction). -/
@[reassoc]
theorem coinduceResAlphaCartIso_hom_naturality {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {N₁ N₂ : ↥(extCartSet S) ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) :
    (coinduceExt R n).map
        ((resMod R (intGridIncl n)).map ((resMod R (alphaCartFunctor S hS)).map φ)) ≫
      (coinduceResAlphaCartIso hS N₂).hom =
      (coinduceResAlphaCartIso hS N₁).hom ≫ (resMod R (alphaCartFunctor S hS)).map φ := by
  rw [← cancel_epi (coinduceResAlphaCartIso hS N₁).inv, Iso.inv_hom_id_assoc,
    ← coinduceResAlphaCartIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Functor-level natural isomorphism between $\mathrm{res}_{\alpha_{\overline{S}}} \⋙
\mathrm{res}_{\mathbb{Z}^n} \⋙ \overline{(-)}$ and $\mathrm{res}_{\alpha_{\overline{S}}}$. -/
noncomputable def coinduceResAlphaCartNatIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) :
    resMod R (alphaCartFunctor S hS) ⋙ resMod R (intGridIncl n) ⋙ coinduceExt R n ≅
      resMod R (alphaCartFunctor S hS) :=
  NatIso.ofComponents (coinduceResAlphaCartIso hS)
    (fun φ ↦ coinduceResAlphaCartIso_hom_naturality hS φ)

/-- Restricting `coinduceResAlphaCartIso hS N` to $\mathbb{Z}^n$ agrees with the counit isomorphism
`resIntGridCoinduceIso`. -/
theorem resMod_intGridIncl_map_coinduceResAlphaCartIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) :
    (resMod R (intGridIncl n)).map (coinduceResAlphaCartIso hS N).hom =
      (resIntGridCoinduceIso
        ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N))).hom := by
  rw [← cancel_epi ((resMod R (intGridIncl n)).map (coinduceResAlphaCartIso hS N).inv),
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact ((resCoinduceAdjunction R n).left_triangle_components
    ((resMod R (alphaCartFunctor S hS)).obj N)).symm

/-- At every $c \in \overline{\mathbb{Z}}^n$, evaluating `coinduceResAlphaCartIso hS N` agrees with
composing `coinduceExtObjIsoLimit` and `limitAlphaCartIso`. -/
theorem coinduceResAlphaCartIso_hom_app {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    (coinduceResAlphaCartIso hS N).hom.app c =
      (coinduceExtObjIsoLimit
          ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N)) c).hom ≫
        (limitAlphaCartIso hS N c).hom := by
  have hInv : (limitAlphaCartIso hS N c).inv =
      (coinduceResAlphaCartIso hS N).inv.app c ≫
        (coinduceExtObjIsoLimit
          ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N)) c).hom := by
    refine limit.hom_ext fun d ↦ ?_
    refine (limitAlphaCartIso_inv_π hS N c d).trans ?_
    have h₁ : (((coinduceResAlphaCartIso hS N).inv.app c ≫
          (coinduceExtObjIsoLimit
            ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N)) c).hom) ≫
        limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙ N) d) =
        (coinduceResAlphaCartIso hS N).inv.app c ≫
          (((coinduceExt R n).obj
              ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N))).map
              (homOfLE d.2) ≫
            ((resCoinduceAdjunction R n).counit.app
              ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N))).app
              d.1) :=
      (Category.assoc _ _ _).trans
        (congrArg ((coinduceResAlphaCartIso hS N).inv.app c ≫ ·)
          (coinduceExtObjIsoLimit_hom_π _ c d))
    have h₂ : (coinduceResAlphaCartIso hS N).inv.app c ≫
          (((coinduceExt R n).obj
              ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N))).map
              (homOfLE d.2) ≫
            ((resCoinduceAdjunction R n).counit.app
              ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N))).app
              d.1) =
        N.map (homOfLE (alphaCart_le_of_le hS d.2)) := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg
        (· ≫ ((resCoinduceAdjunction R n).counit.app
            ((resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N))).app d.1)
        (((coinduceResAlphaCartIso hS N).inv).naturality (homOfLE d.2)).symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (((resMod R (alphaCartFunctor S hS)).obj N).map (homOfLE d.2) ≫ ·)
        (unit_app_app_resIntGridCoinduceIso_hom_app
          ((resMod R (alphaCartFunctor S hS)).obj N) d.1)).trans ?_
      exact Category.comp_id _
    exact (h₁.trans h₂).symm
  apply (cancel_epi ((coinduceResAlphaCartIso hS N).inv.app c)).mp
  apply (cancel_mono (limitAlphaCartIso hS N c).inv).mp
  refine (congrArg (· ≫ (limitAlphaCartIso hS N c).inv)
    (Iso.inv_hom_id_app (coinduceResAlphaCartIso hS N) c)).trans ?_
  refine (Category.id_comp (limitAlphaCartIso hS N c).inv).trans ?_
  refine (hInv.trans (Category.comp_id _).symm).trans ?_
  refine (congrArg (_ ≫ ·) (Iso.hom_inv_id (limitAlphaCartIso hS N c)).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (limitAlphaCartIso hS N c).inv) (Category.assoc _ _ _))

/-- Every module of the form $\mathrm{res}_{\alpha_{\overline{S}}} N$ lies in the essential image of
coinduction. -/
theorem mem_essImage_coinduceExt_resAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ↥(extCartSet S) ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).essImage ((resMod R (alphaCartFunctor S hS)).obj N) :=
  ⟨(resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N),
    ⟨coinduceResAlphaCartIso hS N⟩⟩

/-- If an $R\mathbb{Z}^n$-module $M$ is isomorphic to $\mathrm{res}_{\mathbb{Z}^n}
(\mathrm{res}_{\alpha_{\overline{S}}} N)$, then $\overline{M} \cong
\mathrm{res}_{\alpha_{\overline{S}}} N$. -/
noncomputable def coinduceIsoOfIsoResAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {M : IntGrid n ⥤ ModuleCat.{u} R} {N : ↥(extCartSet S) ⥤ ModuleCat.{u} R}
    (e : M ≅ (resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N)) :
    (coinduceExt R n).obj M ≅ (resMod R (alphaCartFunctor S hS)).obj N :=
  (coinduceExt R n).mapIso e ≪≫ coinduceResAlphaCartIso hS N

/-- For any $R\mathbb{Z}^n$-module $M$ and finite cartesian subset $S \subseteq
\overline{\mathbb{Z}}^n$, $\overline{M}$ is encoded by $\alpha_{\overline{S}}$ if and only if $M$
is encoded by the restriction $\alpha_{\overline{S}}|_{\mathbb{Z}^n}$. -/
theorem isEncodedBy_alphaCartFunctor_coinduceExt_iff {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsEncodedBy (alphaCartFunctor S hS) ((coinduceExt R n).obj M) ↔
      IsEncodedBy (intGridIncl n ⋙ alphaCartFunctor S hS) M := by
  constructor
  · intro hEnc
    exact (hEnc.comp_left (intGridIncl n)).of_iso (resIntGridCoinduceIso M)
  · rintro ⟨N, ⟨iso⟩⟩
    have eM : M ≅ (resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N) :=
      iso.symm ≪≫ Functor.associator (intGridIncl n) (alphaCartFunctor S hS) N
    exact ⟨N, ⟨(coinduceIsoOfIsoResAlphaCart hS eM).symm⟩⟩

end AlphaContinuity

/-! ### Limit continuity of $\beta_S \circ \alpha_{\overline{S}}$ and coinduction isomorphism -/

section BetaAlphaContinuity

/-- Limit continuity of $\beta_S \circ \alpha_{\overline{S}}$ for $RS$-modules: for any finite
cartesian subset $S = S_1 \times \cdots \times S_n \subseteq \overline{\mathbb{Z}}^n$ with
nonempty factors, $RS$-module $Q$, and $c \in \overline{\mathbb{Z}}^n$,
$$\lim_{d \ge c,\, d \in \mathbb{Z}^n} Q((\beta_S \circ \alpha_{\overline{S}})(d)) \cong
Q((\beta_S \circ \alpha_{\overline{S}})(c)).$$ -/
noncomputable def limitBetaAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limit (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
      betaCartFunctor S hS hne ⋙ Q) ≅
      Q.obj (betaCart S hS hne (alphaCart S hS c)) :=
  limitAlphaCartIso hS ((resMod R (betaCartFunctor S hS hne)).obj Q) c

theorem limitBetaAlphaCartIso_def {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limitBetaAlphaCartIso hS hne Q c =
      limitAlphaCartIso hS ((resMod R (betaCartFunctor S hS hne)).obj Q) c := rfl

@[reassoc]
theorem limitBetaAlphaCartIso_inv_π {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (limitBetaAlphaCartIso hS hne Q c).inv ≫
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        betaCartFunctor S hS hne ⋙ Q) d =
      Q.map (homOfLE (betaCart_le_of_le hS hne (alphaCart_le_of_le hS d.2))) :=
  limitAlphaCartIso_inv_π hS ((resMod R (betaCartFunctor S hS hne)).obj Q) c d

/-- Explicit evaluation of `(limitBetaAlphaCartIso hS hne Q c).hom` at any stabilizing integer grid
point $c' \in \mathbb{Z}^n$ with $c \le c'$ and $\alpha_{\overline{S}}(c') =
\alpha_{\overline{S}}(c)$. -/
theorem limitBetaAlphaCartIso_hom_eq_of_alphaCart_eq {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) {c : ExtIntGrid n} {c' : IntGrid n}
    (hcc' : c ≤ intToExtGrid n c')
    (hαc' : alphaCart S hS (intToExtGrid n c') = alphaCart S hS c) :
    (limitBetaAlphaCartIso hS hne Q c).hom =
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        betaCartFunctor S hS hne ⋙ Q) ⟨c', hcc'⟩ ≫
        eqToHom (congrArg (fun x ↦ Q.obj (betaCart S hS hne x)) hαc') :=
  limitAlphaCartIso_hom_eq_of_alphaCart_eq hS ((resMod R (betaCartFunctor S hS hne)).obj Q)
    hcc' hαc'

/-- Naturality of `limitBetaAlphaCartIso` with respect to morphisms of $RS$-modules. -/
@[reassoc]
theorem limMap_limitBetaAlphaCartIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    {Q₁ Q₂ : ↥(cartSet S) ⥤ ModuleCat.{u} R} (φ : Q₁ ⟶ Q₂) (c : ExtIntGrid n) :
    limMap (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        betaCartFunctor S hS hne) φ) ≫
      (limitBetaAlphaCartIso hS hne Q₂ c).hom =
      (limitBetaAlphaCartIso hS hne Q₁ c).hom ≫
        φ.app (betaCart S hS hne (alphaCart S hS c)) :=
  limMap_limitAlphaCartIso_hom hS ((resMod R (betaCartFunctor S hS hne)).map φ) c

/-- The adjunction unit of $\mathrm{res}_{\mathbb{Z}^n} \dashv \overline{(-)}$ is an isomorphism on
every module pulled back along $\beta_S \circ \alpha_{\overline{S}}$. -/
instance instIsIsoUnitResBetaAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) :
    IsIso ((resCoinduceAdjunction R n).unit.app
      ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)) := by
  let eAssoc : (resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q ≅
      (resMod R (alphaCartFunctor S hS)).obj ((resMod R (betaCartFunctor S hS hne)).obj Q) :=
    Functor.associator (alphaCartFunctor S hS) (betaCartFunctor S hS hne) Q
  rw [NatTrans.isIso_app_iff_of_iso (resCoinduceAdjunction R n).unit eAssoc]
  infer_instance

/-- Natural isomorphism of $R\overline{\mathbb{Z}}^n$-modules
$$\overline{\mathrm{res}_{\mathbb{Z}^n}(\mathrm{res}_{\beta_S \circ \alpha_{\overline{S}}} Q)}
\cong \mathrm{res}_{\beta_S \circ \alpha_{\overline{S}}} Q.$$ -/
noncomputable def coinduceResBetaAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).obj
      ((resMod R (intGridIncl n)).obj
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)) ≅
      (resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q :=
  (asIso ((resCoinduceAdjunction R n).unit.app
    ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).symm

theorem coinduceResBetaAlphaCartIso_inv {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) :
    (coinduceResBetaAlphaCartIso hS hne Q).inv =
      (resCoinduceAdjunction R n).unit.app
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q) := rfl

/-- Naturality of `coinduceResBetaAlphaCartIso` in $Q$ (inverse direction). -/
@[reassoc]
theorem coinduceResBetaAlphaCartIso_inv_naturality {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    {Q₁ Q₂ : ↥(cartSet S) ⥤ ModuleCat.{u} R} (φ : Q₁ ⟶ Q₂) :
    (resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).map φ ≫
      (coinduceResBetaAlphaCartIso hS hne Q₂).inv =
      (coinduceResBetaAlphaCartIso hS hne Q₁).inv ≫
        (coinduceExt R n).map ((resMod R (intGridIncl n)).map
          ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).map φ)) :=
  (resCoinduceAdjunction R n).unit.naturality
    ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).map φ)

/-- Naturality of `coinduceResBetaAlphaCartIso` in $Q$ (forward direction). -/
@[reassoc]
theorem coinduceResBetaAlphaCartIso_hom_naturality {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    {Q₁ Q₂ : ↥(cartSet S) ⥤ ModuleCat.{u} R} (φ : Q₁ ⟶ Q₂) :
    (coinduceExt R n).map ((resMod R (intGridIncl n)).map
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).map φ)) ≫
      (coinduceResBetaAlphaCartIso hS hne Q₂).hom =
      (coinduceResBetaAlphaCartIso hS hne Q₁).hom ≫
        (resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).map φ := by
  rw [← cancel_epi (coinduceResBetaAlphaCartIso hS hne Q₁).inv, Iso.inv_hom_id_assoc,
    ← coinduceResBetaAlphaCartIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Functor-level natural isomorphism between $\mathrm{res}_{\beta_S \circ \alpha_{\overline{S}}}
\⋙ \mathrm{res}_{\mathbb{Z}^n} \⋙ \overline{(-)}$ and $\mathrm{res}_{\beta_S \circ
\alpha_{\overline{S}}}$. -/
noncomputable def coinduceResBetaAlphaCartNatIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty) :
    resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) ⋙
      resMod R (intGridIncl n) ⋙ coinduceExt R n ≅
      resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) :=
  NatIso.ofComponents (coinduceResBetaAlphaCartIso hS hne)
    (fun φ ↦ coinduceResBetaAlphaCartIso_hom_naturality hS hne φ)

/-- Restricting `coinduceResBetaAlphaCartIso hS hne Q` to $\mathbb{Z}^n$ agrees with the counit
isomorphism `resIntGridCoinduceIso`. -/
theorem resMod_intGridIncl_map_coinduceResBetaAlphaCartIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) :
    (resMod R (intGridIncl n)).map (coinduceResBetaAlphaCartIso hS hne Q).hom =
      (resIntGridCoinduceIso ((resMod R (intGridIncl n)).obj
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).hom := by
  rw [← cancel_epi ((resMod R (intGridIncl n)).map (coinduceResBetaAlphaCartIso hS hne Q).inv),
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact ((resCoinduceAdjunction R n).left_triangle_components
    ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)).symm

/-- At every $c \in \overline{\mathbb{Z}}^n$, evaluating `coinduceResBetaAlphaCartIso hS hne Q`
agrees with composing `coinduceExtObjIsoLimit` and `limitBetaAlphaCartIso`. -/
theorem coinduceResBetaAlphaCartIso_hom_app {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    (coinduceResBetaAlphaCartIso hS hne Q).hom.app c =
      (coinduceExtObjIsoLimit ((resMod R (intGridIncl n)).obj
          ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)) c).hom ≫
        (limitBetaAlphaCartIso hS hne Q c).hom := by
  have hInv : (limitBetaAlphaCartIso hS hne Q c).inv =
      (coinduceResBetaAlphaCartIso hS hne Q).inv.app c ≫
        (coinduceExtObjIsoLimit ((resMod R (intGridIncl n)).obj
          ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)) c).hom := by
    refine limit.hom_ext fun d ↦ ?_
    refine (limitBetaAlphaCartIso_inv_π hS hne Q c d).trans ?_
    have h₁ : (((coinduceResBetaAlphaCartIso hS hne Q).inv.app c ≫
          (coinduceExtObjIsoLimit ((resMod R (intGridIncl n)).obj
            ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)) c).hom) ≫
        limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
          betaCartFunctor S hS hne ⋙ Q) d) =
        (coinduceResBetaAlphaCartIso hS hne Q).inv.app c ≫
          (((coinduceExt R n).obj ((resMod R (intGridIncl n)).obj
              ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).map
              (homOfLE d.2) ≫
            ((resCoinduceAdjunction R n).counit.app ((resMod R (intGridIncl n)).obj
              ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).app d.1) :=
      (Category.assoc _ _ _).trans
        (congrArg ((coinduceResBetaAlphaCartIso hS hne Q).inv.app c ≫ ·)
          (coinduceExtObjIsoLimit_hom_π _ c d))
    have h₂ : (coinduceResBetaAlphaCartIso hS hne Q).inv.app c ≫
          (((coinduceExt R n).obj ((resMod R (intGridIncl n)).obj
              ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).map
              (homOfLE d.2) ≫
            ((resCoinduceAdjunction R n).counit.app ((resMod R (intGridIncl n)).obj
              ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).app d.1) =
        Q.map (homOfLE (betaCart_le_of_le hS hne (alphaCart_le_of_le hS d.2))) := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg
        (· ≫ ((resCoinduceAdjunction R n).counit.app ((resMod R (intGridIncl n)).obj
            ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).app d.1)
        (((coinduceResBetaAlphaCartIso hS hne Q).inv).naturality (homOfLE d.2)).symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg
        (((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q).map
          (homOfLE d.2) ≫ ·)
        (unit_app_app_resIntGridCoinduceIso_hom_app
          ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q) d.1)).trans ?_
      exact Category.comp_id _
    exact (h₁.trans h₂).symm
  apply (cancel_epi ((coinduceResBetaAlphaCartIso hS hne Q).inv.app c)).mp
  apply (cancel_mono (limitBetaAlphaCartIso hS hne Q c).inv).mp
  refine (congrArg (· ≫ (limitBetaAlphaCartIso hS hne Q c).inv)
    (Iso.inv_hom_id_app (coinduceResBetaAlphaCartIso hS hne Q) c)).trans ?_
  refine (Category.id_comp (limitBetaAlphaCartIso hS hne Q c).inv).trans ?_
  refine (hInv.trans (Category.comp_id _).symm).trans ?_
  refine (congrArg (_ ≫ ·) (Iso.hom_inv_id (limitBetaAlphaCartIso hS hne Q c)).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (limitBetaAlphaCartIso hS hne Q c).inv) (Category.assoc _ _ _))

/-- Every module of the form $\mathrm{res}_{\beta_S \circ \alpha_{\overline{S}}} Q$ lies in the
essential image of coinduction. -/
theorem mem_essImage_coinduceExt_resBetaAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).essImage
      ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q) :=
  ⟨(resMod R (intGridIncl n)).obj
      ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q),
    ⟨coinduceResBetaAlphaCartIso hS hne Q⟩⟩

/-- If an $R\mathbb{Z}^n$-module $M$ is isomorphic to $\mathrm{res}_{\mathbb{Z}^n}
(\mathrm{res}_{\beta_S \circ \alpha_{\overline{S}}} Q)$, then $\overline{M} \cong
\mathrm{res}_{\beta_S \circ \alpha_{\overline{S}}} Q$. -/
noncomputable def coinduceIsoOfIsoResBetaAlphaCart {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    {M : IntGrid n ⥤ ModuleCat.{u} R} {Q : ↥(cartSet S) ⥤ ModuleCat.{u} R}
    (e : M ≅ (resMod R (intGridIncl n)).obj
      ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q)) :
    (coinduceExt R n).obj M ≅
      (resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q :=
  (coinduceExt R n).mapIso e ≪≫ coinduceResBetaAlphaCartIso hS hne Q

/-- For any $R\mathbb{Z}^n$-module $M$ and finite cartesian subset $S \subseteq
\overline{\mathbb{Z}}^n$ with nonempty factors, $\overline{M}$ is encoded by
$\beta_S \circ \alpha_{\overline{S}}$ if and only if $M$ is encoded by the restriction
$(\beta_S \circ \alpha_{\overline{S}})|_{\mathbb{Z}^n}$. -/
theorem isEncodedBy_alphaBetaCartFunctor_coinduceExt_iff {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsEncodedBy (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) ((coinduceExt R n).obj M) ↔
      IsEncodedBy (intGridIncl n ⋙ alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) M := by
  constructor
  · intro hEnc
    exact (hEnc.comp_left (intGridIncl n)).of_iso (resIntGridCoinduceIso M)
  · rintro ⟨Q, ⟨iso⟩⟩
    have eM : M ≅ (resMod R (intGridIncl n)).obj
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q) :=
      iso.symm ≪≫
        Functor.associator (intGridIncl n) (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) Q
    exact ⟨Q, ⟨(coinduceIsoOfIsoResBetaAlphaCart hS hne eM).symm⟩⟩

/-- At any $c \in \overline{S}$, where $\alpha_{\overline{S}}(c) = c$, evaluating
`coinduceResBetaAlphaCartIso` yields an isomorphism with $Q(\beta_S(c))$. -/
noncomputable def coinduceResBetaAlphaCartObjExtCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (Q : ↥(cartSet S) ⥤ ModuleCat.{u} R) (c : ↥(extCartSet S)) :
    ((coinduceExt R n).obj
      ((resMod R (intGridIncl n)).obj
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q))).obj c.1 ≅
      Q.obj (betaCart S hS hne c) :=
  (coinduceResBetaAlphaCartIso hS hne Q).app c.1 ≪≫
    eqToIso (congrArg (fun x ↦ Q.obj (betaCart S hS hne x)) (alphaCart_eq_self_of_mem hS c))

end BetaAlphaContinuity

/-! ### Limit continuity for ambient $R\overline{\mathbb{Z}}^n$-modules and constant benchmark -/

section AmbientExtModContinuity

/-- Limit continuity of $\alpha_{\overline{S}}$ for an ambient $R\overline{\mathbb{Z}}^n$-module
$N$: for every $c \in \overline{\mathbb{Z}}^n$,
$$\lim_{d \ge c,\, d \in \mathbb{Z}^n} N(\alpha_{\overline{S}}(d)) \cong
N(\alpha_{\overline{S}}(c)).$$ -/
noncomputable def limitExtModAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limit (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
      subposetIncl (extCartSet S) ⋙ N) ≅
      N.obj (alphaCart S hS c).1 :=
  limitAlphaCartIso hS ((resSubposet R (extCartSet S)).obj N) c

theorem limitExtModAlphaCartIso_def {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limitExtModAlphaCartIso hS N c =
      limitAlphaCartIso hS ((resSubposet R (extCartSet S)).obj N) c := rfl

@[reassoc]
theorem limitExtModAlphaCartIso_inv_π {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (limitExtModAlphaCartIso hS N c).inv ≫
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        subposetIncl (extCartSet S) ⋙ N) d =
      N.map (homOfLE (alphaCart_le_of_le hS d.2)) :=
  limitAlphaCartIso_inv_π hS ((resSubposet R (extCartSet S)).obj N) c d

/-- Explicit evaluation of `(limitExtModAlphaCartIso hS N c).hom` at a stabilizing integer grid
point $c' \in \mathbb{Z}^n$. -/
theorem limitExtModAlphaCartIso_hom_eq_of_alphaCart_eq {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) {c : ExtIntGrid n} {c' : IntGrid n}
    (hcc' : c ≤ intToExtGrid n c')
    (hαc' : alphaCart S hS (intToExtGrid n c') = alphaCart S hS c) :
    (limitExtModAlphaCartIso hS N c).hom =
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        subposetIncl (extCartSet S) ⋙ N) ⟨c', hcc'⟩ ≫
        eqToHom (congrArg (fun x : ↥(extCartSet S) ↦ N.obj x.1) hαc') :=
  limitAlphaCartIso_hom_eq_of_alphaCart_eq hS ((resSubposet R (extCartSet S)).obj N) hcc' hαc'

/-- Naturality of `limitExtModAlphaCartIso` in $N$. -/
@[reassoc]
theorem limMap_limitExtModAlphaCartIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    {N₁ N₂ : ExtIntGrid n ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) (c : ExtIntGrid n) :
    limMap (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        subposetIncl (extCartSet S)) φ) ≫
      (limitExtModAlphaCartIso hS N₂ c).hom =
      (limitExtModAlphaCartIso hS N₁ c).hom ≫ φ.app (alphaCart S hS c).1 :=
  limMap_limitAlphaCartIso_hom hS ((resSubposet R (extCartSet S)).map φ) c

/-- Natural coinduction isomorphism for an ambient $R\overline{\mathbb{Z}}^n$-module pulled back
along $\alpha_{\overline{S}}$. -/
noncomputable def coinduceResExtModAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).obj
      ((resMod R (intGridIncl n)).obj
        ((resMod R (alphaCartFunctor S hS)).obj ((resSubposet R (extCartSet S)).obj N))) ≅
      (resMod R (alphaCartFunctor S hS)).obj ((resSubposet R (extCartSet S)).obj N) :=
  coinduceResAlphaCartIso hS ((resSubposet R (extCartSet S)).obj N)

/-- Limit continuity of $\beta_S \circ \alpha_{\overline{S}}$ for an ambient
$R\overline{\mathbb{Z}}^n$-module $N$ when each coordinate factor $S_i$ is finite and nonempty:
$$\lim_{d \ge c,\, d \in \mathbb{Z}^n} N((\beta_S \circ \alpha_{\overline{S}})(d)) \cong
N((\beta_S \circ \alpha_{\overline{S}})(c)).$$ -/
noncomputable def limitExtModBetaAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limit (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
      betaCartFunctor S hS hne ⋙ subposetIncl (cartSet S) ⋙ N) ≅
      N.obj (betaCart S hS hne (alphaCart S hS c)).1 :=
  limitBetaAlphaCartIso hS hne ((resSubposet R (cartSet S)).obj N) c

theorem limitExtModBetaAlphaCartIso_def {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    limitExtModBetaAlphaCartIso hS hne N c =
      limitBetaAlphaCartIso hS hne ((resSubposet R (cartSet S)).obj N) c := rfl

@[reassoc]
theorem limitExtModBetaAlphaCartIso_inv_π {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) (d : intGridIci c) :
    (limitExtModBetaAlphaCartIso hS hne N c).inv ≫
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        betaCartFunctor S hS hne ⋙ subposetIncl (cartSet S) ⋙ N) d =
      N.map (homOfLE (betaCart_le_of_le hS hne (alphaCart_le_of_le hS d.2))) :=
  limitBetaAlphaCartIso_inv_π hS hne ((resSubposet R (cartSet S)).obj N) c d

/-- Explicit evaluation of `(limitExtModBetaAlphaCartIso hS hne N c).hom` at a stabilizing integer
grid point $c' \in \mathbb{Z}^n$. -/
theorem limitExtModBetaAlphaCartIso_hom_eq_of_alphaCart_eq {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) {c : ExtIntGrid n} {c' : IntGrid n}
    (hcc' : c ≤ intToExtGrid n c')
    (hαc' : alphaCart S hS (intToExtGrid n c') = alphaCart S hS c) :
    (limitExtModBetaAlphaCartIso hS hne N c).hom =
      limit.π (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        betaCartFunctor S hS hne ⋙ subposetIncl (cartSet S) ⋙ N) ⟨c', hcc'⟩ ≫
        eqToHom (congrArg (fun x ↦ N.obj (betaCart S hS hne x).1) hαc') :=
  limitBetaAlphaCartIso_hom_eq_of_alphaCart_eq hS hne ((resSubposet R (cartSet S)).obj N) hcc' hαc'

/-- Naturality of `limitExtModBetaAlphaCartIso` in $N$. -/
@[reassoc]
theorem limMap_limitExtModBetaAlphaCartIso_hom {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    {N₁ N₂ : ExtIntGrid n ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) (c : ExtIntGrid n) :
    limMap (Functor.whiskerLeft (intGridIciProj c ⋙ intGridIncl n ⋙ alphaCartFunctor S hS ⋙
        betaCartFunctor S hS hne ⋙ subposetIncl (cartSet S)) φ) ≫
      (limitExtModBetaAlphaCartIso hS hne N₂ c).hom =
      (limitExtModBetaAlphaCartIso hS hne N₁ c).hom ≫
        φ.app (betaCart S hS hne (alphaCart S hS c)).1 :=
  limMap_limitBetaAlphaCartIso_hom hS hne ((resSubposet R (cartSet S)).map φ) c

/-- Natural coinduction isomorphism for an ambient $R\overline{\mathbb{Z}}^n$-module pulled back
along $\beta_S \circ \alpha_{\overline{S}}$. -/
noncomputable def coinduceResExtModBetaAlphaCartIso {R : Type u} [CommRing R] {n : ℕ}
    {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) (hne : ∀ i, (S i).Nonempty)
    (N : ExtIntGrid n ⥤ ModuleCat.{u} R) :
    (coinduceExt R n).obj
      ((resMod R (intGridIncl n)).obj
        ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj
          ((resSubposet R (cartSet S)).obj N))) ≅
      (resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj
        ((resSubposet R (cartSet S)).obj N) :=
  coinduceResBetaAlphaCartIso hS hne ((resSubposet R (cartSet S)).obj N)

/-- Coinducing the constant $R\mathbb{Z}^n$-module with fiber $V$ yields the constant
$R\overline{\mathbb{Z}}^n$-module with fiber $V$ (including at all infinitary points). -/
noncomputable def coinduceConstIso {R : Type u} [CommRing R] (n : ℕ) (V : ModuleCat.{u} R) :
    (coinduceExt R n).obj ((Functor.const (IntGrid n)).obj V) ≅
      (Functor.const (ExtIntGrid n)).obj V := by
  let S : Fin n → Set (WithBot ℤ) := fun _ ↦ ∅
  have hS : ∀ i : Fin n, (S i).Finite := fun _ ↦ Set.finite_empty
  let N : ↥(extCartSet S) ⥤ ModuleCat.{u} R := (Functor.const ↥(extCartSet S)).obj V
  have eInt : (Functor.const (IntGrid n)).obj V ≅
      (resMod R (intGridIncl n)).obj ((resMod R (alphaCartFunctor S hS)).obj N) :=
    Iso.refl _
  have eExt : (resMod R (alphaCartFunctor S hS)).obj N ≅
      (Functor.const (ExtIntGrid n)).obj V :=
    Iso.refl _
  exact coinduceIsoOfIsoResAlphaCart hS eInt ≪≫ eExt

end AmbientExtModContinuity

end Papers.arxiv_2301_08538
