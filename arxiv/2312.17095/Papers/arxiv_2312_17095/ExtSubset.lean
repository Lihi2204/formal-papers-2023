module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.SetLike.Basic
public import Papers.arxiv_2312_17095.SetIneq

import Mathlib.Tactic.Linarith

/-!
# Extensional Subsets

Formalization of Section 3 ("Extensional subsets") of Iosif Petrakis,
"Topologies of open complemented subsets" (`arXiv:2312.17095v1`), covering extensional properties
(`IsExtProp`), non-extensional predicates on rational Cauchy sequences (`RatCauchySeq`,
`not_isExtProp_nthEq`), extensional subsets (`ExtSubset`) with `SetLike`, `PartialOrder`,
`CompleteLattice`, and `Setoid` structures, inherited subtype inequalities, canonical subsets
(`univ`, `singleton`, `natOne`, `natTwo`, `diag`, `weakEmpty`, `extEmpty`), operations (`union`,
`inter`, `sdiff`, `image`, `preimage`, `prod`, `iUnion`, `iInter`, `sUnion`, `sInter`, `ineqCompl`,
`compl`), image/preimage/product and inequality-complement laws, and tightness/stability notions
(`IsOneTight`, `IsZeroTight`, `IsIneqStable`, `IsNegStable`, `IsLeftCotight`, `IsRightCotight`,
metric open balls).

## Main declarations

* `Papers.«arxiv-2312.17095».IsExtProp`, `Papers.«arxiv-2312.17095».RatCauchySeq`,
  `Papers.«arxiv-2312.17095».not_isExtProp_nthEq`.
* `Papers.«arxiv-2312.17095».ExtSubset`, `Papers.«arxiv-2312.17095».ExtSubset.instSetLike`,
  `Papers.«arxiv-2312.17095».ExtSubset.instPartialOrder`,
  `Papers.«arxiv-2312.17095».ExtSubset.instCompleteLattice`,
  `Papers.«arxiv-2312.17095».ExtSubset.instSetoid`,
  `Papers.«arxiv-2312.17095».ExtSubset.equiv_iff_eq`.
* `Papers.«arxiv-2312.17095».instIneqSubtype`, `Papers.«arxiv-2312.17095».instIsExtIneqSubtype`,
  `Papers.«arxiv-2312.17095».instIsApartnessSubtype`,
  `Papers.«arxiv-2312.17095».ExtSubset.incl`.
* `Papers.«arxiv-2312.17095».ExtSubset.univ`, `Papers.«arxiv-2312.17095».ExtSubset.singleton`,
  `Papers.«arxiv-2312.17095».ExtSubset.natOne`, `Papers.«arxiv-2312.17095».ExtSubset.natTwo`,
  `Papers.«arxiv-2312.17095».ExtSubset.diag`, `Papers.«arxiv-2312.17095».ExtSubset.weakEmpty`,
  `Papers.«arxiv-2312.17095».ExtSubset.extEmpty`,
  `Papers.«arxiv-2312.17095».ExtSubset.IsEmpty`.
* `Papers.«arxiv-2312.17095».ExtSubset.union`, `Papers.«arxiv-2312.17095».ExtSubset.inter`,
  `Papers.«arxiv-2312.17095».ExtSubset.sdiff`, `Papers.«arxiv-2312.17095».ExtSubset.image`,
  `Papers.«arxiv-2312.17095».ExtSubset.preimage`, `Papers.«arxiv-2312.17095».ExtSubset.prod`,
  `Papers.«arxiv-2312.17095».ExtSubset.iUnion`, `Papers.«arxiv-2312.17095».ExtSubset.iInter`,
  `Papers.«arxiv-2312.17095».ExtSubset.sUnion`, `Papers.«arxiv-2312.17095».ExtSubset.sInter`,
  `Papers.«arxiv-2312.17095».ExtSubset.ineqCompl`,
  `Papers.«arxiv-2312.17095».ExtSubset.compl`.
* Image/preimage/product laws: `ExtSubset.preimage_extEmpty`, `ExtSubset.image_extEmpty`,
  `ExtSubset.preimage_union`, `ExtSubset.preimage_inter`, `ExtSubset.preimage_sUnion`,
  `ExtSubset.preimage_sInter`, `ExtSubset.image_union`, `ExtSubset.image_inter_le`,
  `ExtSubset.image_sUnion`, `ExtSubset.image_sInter_le`, `ExtSubset.le_preimage_image`,
  `ExtSubset.image_preimage_le`, `ExtSubset.image_preimage_inter`,
  `ExtSubset.image_preimage_eq_inter_image_univ`, `ExtSubset.prod_union`, `ExtSubset.prod_inter`,
  `ExtSubset.prod_sdiff`, `ExtSubset.forall_eq_preimage_image_iff_isEmbedding`,
  `ExtSubset.forall_eq_image_preimage_iff_isSurjection`,
  `ExtSubset.forall_image_inter_eq_iff_isEmbedding`, `ExtSubset.image_sInter_of_isEmbedding`,
  `not_image_sInter_of_empty_without_surjection`, `ExtSubset.preimage_comp`,
  `ExtSubset.image_comp`.
* Inequality-complement laws: `ExtSubset.univ_ineqCompl_eq_extEmpty`,
  `ExtSubset.extEmpty_ineqCompl_eq_univ`, `ExtSubset.iUnion_ineqCompl`,
  `ExtSubset.iUnion_ineqCompl_le_iInter_ineqCompl`, `ExtSubset.le_ineqCompl_iff`,
  `ExtSubset.le_ineqCompl_ineqCompl`, `ExtSubset.ineqCompl_ineqCompl_ineqCompl`,
  `not_le_ineqCompl_symm_without_symm`, `not_le_double_ineqCompl_without_symm`,
  `ExtSubset.preimage_ineqCompl_le`, `ExtSubset.ineqCompl_preimage_le`,
  `ExtSubset.image_ineqCompl_le`, `ExtSubset.ineqCompl_image_le`.
* Tightness and stability: `ExtSubset.IsOneTight`, `ExtSubset.IsZeroTight`,
  `ExtSubset.IsIneqStable`, `ExtSubset.IsNegStable`, `ExtSubset.IsLeftCotight`,
  `ExtSubset.IsRightCotight`, `ExtSubset.isOneTight_extEmpty`, `ExtSubset.isOneTight_univ`,
  `ExtSubset.isOneTight_of_isDiscreteIneq`, `ExtSubset.isOneTight_iUnion`,
  `ExtSubset.IsZeroTight.isNegStable`, `ExtSubset.IsOneTight.isZeroTight_of_isNegStable`,
  `ExtSubset.IsIneqStable.isRightCotight`, `ExtSubset.IsIneqStable.isLeftCotight`,
  `not_isIneqStable_imp_isLeftCotight_without_cotrans`,
  `ExtSubset.IsRightCotight.isIneqStable_of_isOneTight`, `ExtSubset.IsOneTight.isLeftCotight`,
  `not_isOneTight_imp_isLeftCotight_without_symm`, `ExtSubset.metricOpenBall`,
  `ExtSubset.isOneTight_metricOpenBall`.

## Source correspondence

* `main.tex`, Section 3 (`\label{sec: sub}`, lines 1719–2053), plus
  singleton notation at line 2596: Definitions `\label{def: extsubset}`, `\label{def: extempty}`,
  `\label{def: extunion}`, tightness/stability definition (lines 1971–1985); Propositions
  `\label{prp: extempty1}`, `\label{prp: extempty2}`, `\label{prp: tight1}`; and remarks on
  non-extensional predicates (lines 1751–1755) and metric open balls (line 2033).

## Formalization notes

* In `\label{prp: extempty1}`(xii)–(xiii) (lines 1870, 1872), `A \cap D` for `A \subseteq X` and
  `D \subseteq Y` is a typo for `A \times D` (`ExtSubset.prod_inter`, `ExtSubset.prod_sdiff`). In
  `\label{prp: extempty2}`(vii) (line 1914), `C^{\neq_X}` for `C \subseteq Y` is a typo for
  `C^{\neq_Y}` (`ExtSubset.preimage_ineqCompl_le`).
* In `\label{prp: extempty1}`(xvii) (lines 1880–1881),
  `f(\bigcap \mathcal{G}) = \bigcap f(\mathcal{G})` for an embedding `f` requires `\mathcal{G}` to
  be inhabited (or `f` surjective): when `\mathcal{G}` is empty, LHS `= f(X)` and RHS `= Y`
  (`not_image_sInter_of_empty_without_surjection`). Both the general formula
  (`ExtSubset.image_sInter_eq_inter_image_univ_of_isEmbedding`) and the inhabited case
  (`ExtSubset.image_sInter_of_isEmbedding`) are proved.
* Propositions `\label{prp: extempty2}`(v)–(vi) (lines 1910–1912) and `\label{prp: tight1}`(viii)
  (line 2023) fail without symmetry (`IsSymmIneq`) on `Bool` (`not_le_ineqCompl_symm_without_symm`,
  `not_le_double_ineqCompl_without_symm`, `not_isOneTight_imp_isLeftCotight_without_symm`), and hold
  under `[IsSymmIneq X]`.
* In `\label{prp: tight1}`(vi) (line 2019), `\neq_X`-stability implies right-cotightness
  unconditionally (`ExtSubset.IsIneqStable.isRightCotight`), whereas left-cotightness fails without
  cotransitivity on `Fin 3` (`not_isIneqStable_imp_isLeftCotight_without_cotrans`) and holds under
  `[IsApartness X]` (`ExtSubset.IsIneqStable.isLeftCotight`).
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v w

/-! ### Extensional properties and non-extensional coordinate predicates -/

/-- A predicate `P : X → Prop` on a Bishop set `(X, ≈)` is extensional if `x ≈ y` and `P x` imply
`P y`. -/
def IsExtProp {X : Type u} [Setoid X] (P : X → Prop) : Prop :=
  ∀ {x y : X}, x ≈ y → P x → P y

theorem isExtProp_def {X : Type u} [Setoid X] (P : X → Prop) :
    IsExtProp P ↔ ∀ {x y : X}, x ≈ y → P x → P y := Iff.rfl

/-- An extensional property is invariant under setoid equivalence. -/
theorem IsExtProp.iff {X : Type u} [Setoid X] {P : X → Prop} (hP : IsExtProp P)
    {x y : X} (hxy : x ≈ y) : P x ↔ P y :=
  ⟨hP hxy, hP (Setoid.symm hxy)⟩

/-- A Cauchy sequence of rational numbers, modeling elements of Bishop's set of reals before
quotienting by co-convergence. -/
@[ext]
structure RatCauchySeq where
  /-- The underlying sequence of rationals. -/
  seq : ℕ → ℚ
  /-- Cauchy modulus condition with respect to rational distance. -/
  isCauchy : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, |seq m - seq k| < ε

/-- Co-convergence setoid on rational Cauchy sequences: `x ≈ y` iff `|x_m - y_m| → 0`. -/
instance RatCauchySeq.instSetoid : Setoid RatCauchySeq where
  r x y := ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, |x.seq m - y.seq m| < ε
  iseqv :=
    ⟨fun x ε hε ↦ ⟨0, fun m _ ↦ by simpa using hε⟩,
     fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m hm ↦ by simpa [abs_sub_comm] using hN m hm⟩,
     fun {x y z} h1 h2 ε hε ↦ by
       rcases h1 (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
       rcases h2 (ε / 2) (half_pos hε) with ⟨N2, hN2⟩
       refine ⟨max N1 N2, fun m hm ↦ ?_⟩
       have hlt1 := hN1 m (le_of_max_le_left hm)
       have hlt2 := hN2 m (le_of_max_le_right hm)
       have htri : |x.seq m - z.seq m| ≤ |x.seq m - y.seq m| + |y.seq m - z.seq m| := by
         have hsub : x.seq m - z.seq m = (x.seq m - y.seq m) + (y.seq m - z.seq m) := by ring
         rw [hsub]; exact abs_add_le _ _
       linarith⟩

/-- The coordinate predicate `P_{n, q}(x) :⇔ x_n = q` on rational Cauchy sequences. -/
def RatCauchySeq.nthEq (n : ℕ) (q : ℚ) (x : RatCauchySeq) : Prop := x.seq n = q

theorem RatCauchySeq.nthEq_def (n : ℕ) (q : ℚ) (x : RatCauchySeq) :
    RatCauchySeq.nthEq n q x ↔ x.seq n = q := Iff.rfl

/-- For every `n : ℕ` and `q : ℚ`, the coordinate predicate `x ↦ x_n = q` on `RatCauchySeq` is not
extensional with respect to co-convergence. -/
theorem not_isExtProp_nthEq (n : ℕ) (q : ℚ) : ¬ IsExtProp (RatCauchySeq.nthEq n q) := by
  intro hext
  let x : RatCauchySeq := ⟨fun _ ↦ q, fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩⟩
  let y : RatCauchySeq :=
    ⟨fun k ↦ if k = n then q + 1 else q, fun ε hε ↦ ⟨n + 1, fun m hm k hk ↦ by
      have hmn : m ≠ n := by omega
      have hkn : k ≠ n := by omega
      simpa [hmn, hkn] using hε⟩⟩
  have hxy : x ≈ y := fun ε hε ↦ ⟨n + 1, fun m hm ↦ by
    have hmn : m ≠ n := by omega
    simpa [x, y, hmn] using hε⟩
  have hyn : RatCauchySeq.nthEq n q y := hext hxy rfl
  change (if n = n then q + 1 else q) = q at hyn
  simp at hyn

/-! ### Extensional subsets (`ExtSubset`) and inherited subtype inequalities -/

/-- An extensional subset of a Bishop set `(X, ≈)`: a carrier `Set X` closed under `≈`. -/
structure ExtSubset (X : Type u) [Setoid X] where
  /-- The underlying carrier set. -/
  carrier : Set X
  /-- Closure of membership under setoid equivalence. -/
  isExt' : ∀ {x y : X}, x ≈ y → x ∈ carrier → y ∈ carrier

namespace ExtSubset

section Basic

variable {X : Type u} [Setoid X]

/-- `SetLike` instance identifying an extensional subset with its underlying `Set X`. -/
instance instSetLike : SetLike (ExtSubset X) X where
  coe := ExtSubset.carrier
  coe_injective A B h := by cases A; cases B; cases h; rfl

@[simp, grind =] theorem mem_carrier {A : ExtSubset X} {x : X} : x ∈ A.carrier ↔ x ∈ A := Iff.rfl
@[simp, grind =]
theorem mem_mk (s : Set X) (hs : ∀ {x y : X}, x ≈ y → x ∈ s → y ∈ s) (x : X) :
    x ∈ ExtSubset.mk s hs ↔ x ∈ s := Iff.rfl
@[simp]
theorem coe_mk (s : Set X) (hs : ∀ {x y : X}, x ≈ y → x ∈ s → y ∈ s) :
    ((ExtSubset.mk s hs : ExtSubset X) : Set X) = s := rfl

/-- Two extensional subsets are equal if and only if they have the same elements. -/
@[ext]
theorem ext {A B : ExtSubset X} (h : ∀ x : X, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

/-- Separation constructor `X_P` building an `ExtSubset X` from an extensional property `P`. -/
def ofPred (P : X → Prop) (hP : IsExtProp P) : ExtSubset X :=
  ⟨{x : X | P x}, fun hxy hx ↦ hP hxy hx⟩

theorem ofPred_def (P : X → Prop) (hP : IsExtProp P) (x : X) : x ∈ ofPred P hP ↔ P x := Iff.rfl
@[simp, grind =]
theorem mem_ofPred (P : X → Prop) (hP : IsExtProp P) (x : X) : x ∈ ofPred P hP ↔ P x := Iff.rfl

/-- Membership in an extensional subset is preserved by setoid equivalence. -/
theorem isExt (A : ExtSubset X) {x y : X} (hxy : x ≈ y) (hx : x ∈ A) : y ∈ A := A.isExt' hxy hx

/-- Equivalent elements of `X` have equivalent membership in `A`. -/
theorem mem_congr (A : ExtSubset X) {x y : X} (hxy : x ≈ y) : x ∈ A ↔ y ∈ A :=
  ⟨A.isExt hxy, A.isExt (Setoid.symm hxy)⟩

/-- Membership in an extensional subset defines an extensional property on `X`. -/
theorem isExtProp_mem (A : ExtSubset X) : IsExtProp (fun x ↦ x ∈ A) :=
  fun hxy hx ↦ A.isExt hxy hx

/-- Inclusion partial order on `ExtSubset X`: `A ≤ B ↔ ∀ x ∈ A, x ∈ B`. -/
instance instPartialOrder : PartialOrder (ExtSubset X) := PartialOrder.ofSetLike (ExtSubset X)

theorem le_def (A B : ExtSubset X) : A ≤ B ↔ ∀ ⦃x : X⦄, x ∈ A → x ∈ B := Iff.rfl
theorem le_iff {A B : ExtSubset X} : A ≤ B ↔ ∀ x : X, x ∈ A → x ∈ B := Iff.rfl

/-- Bishop-style equality on `ExtSubset X`: mutual inclusion `A ≤ B ∧ B ≤ A`. -/
instance instSetoid : Setoid (ExtSubset X) where
  r A B := A ≤ B ∧ B ≤ A
  iseqv :=
    ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun h ↦ ⟨h.2, h.1⟩, fun h1 h2 ↦ ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩⟩

theorem equiv_def (A B : ExtSubset X) : (A ≈ B) ↔ A ≤ B ∧ B ≤ A := Iff.rfl

/-- Mutual-inclusion equivalence on `ExtSubset X` coincides with equality. -/
@[simp, grind =]
theorem equiv_iff_eq (A B : ExtSubset X) : (A ≈ B) ↔ A = B :=
  ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ h ▸ Setoid.refl A⟩

/-- Canonical inclusion `SetoidFun` from the subtype `↥A` of an extensional subset into `X`. -/
def incl (A : ExtSubset X) : SetoidFun ↥A X := ⟨Subtype.val, fun h ↦ h⟩

theorem incl_def (A : ExtSubset X) (x : ↥A) : A.incl x = (x : X) := rfl
@[simp, grind =] theorem incl_apply (A : ExtSubset X) (x : ↥A) : A.incl x = (x : X) := rfl

/-- The canonical inclusion `↥A → X` is an embedding. -/
theorem isEmbedding_incl (A : ExtSubset X) : A.incl.IsEmbedding := fun _ _ h ↦ h

end Basic

end ExtSubset

section SubtypeIneq

variable {X : Type u} {P : X → Prop}

/-- Canonical inequality on a subtype `{x : X // P x}` inherited from `Ineq X`. -/
scoped instance instIneqSubtype [Ineq X] : Ineq (Subtype P) where
  toSetoid := inferInstance
  ineq x y := (x : X) ≠ᵢ (y : X)
  irrefl_of_equiv h := Ineq.irrefl_of_equiv h

@[simp, grind =]
theorem subtype_ineq_iff [Ineq X] (x y : Subtype P) : (x ≠ᵢ y) ↔ ((x : X) ≠ᵢ (y : X)) := Iff.rfl

/-- Extensionality of `≠ᵢ` is inherited by subtypes. -/
scoped instance instIsExtIneqSubtype [Ineq X] [IsExtIneq X] : IsExtIneq (Subtype P) where
  ext {x x' y y'} hx hy h :=
    @IsExtIneq.ext X _ _ (x : X) (x' : X) (y : X) (y' : X) hx hy ((subtype_ineq_iff x y).mp h)

/-- Tightness of `≠ᵢ` is inherited by subtypes. -/
scoped instance instIsTightIneqSubtype [Ineq X] [IsTightIneq X] : IsTightIneq (Subtype P) where
  tight {x y} h := @IsTightIneq.tight X _ _ (x : X) (y : X) (by simpa [subtype_ineq_iff] using h)

/-- Symmetry of `≠ᵢ` is inherited by subtypes. -/
scoped instance instIsSymmIneqSubtype [Ineq X] [IsSymmIneq X] : IsSymmIneq (Subtype P) where
  symm {x y} h := @IsSymmIneq.symm X _ _ (x : X) (y : X) ((subtype_ineq_iff x y).mp h)

/-- Cotransitivity of `≠ᵢ` is inherited by subtypes. -/
scoped instance instIsCotransIneqSubtype [Ineq X] [IsCotransIneq X] :
    IsCotransIneq (Subtype P) where
  cotrans {x y} h z :=
    @IsCotransIneq.cotrans X _ _ (x : X) (y : X) ((subtype_ineq_iff x y).mp h) (z : X)

/-- Apartness is inherited by subtypes. -/
scoped instance instIsApartnessSubtype [Ineq X] [IsApartness X] : IsApartness (Subtype P) where

/-- Discreteness of `≠ᵢ` is inherited by subtypes. -/
scoped instance instIsDiscreteIneqSubtype [Ineq X] [IsDiscreteIneq X] :
    IsDiscreteIneq (Subtype P) where
  discrete x y := IsDiscreteIneq.discrete (x : X) (y : X)

/-- For `A : ExtSubset X` with `[Ineq X]`, the canonical inclusion `↥A → X` is a strongly
extensional strong injection. -/
theorem ExtSubset.isStronglyExtensional_incl [Ineq X] (A : ExtSubset X) :
    A.incl.IsStronglyExtensional ∧ A.incl.IsStrongInj :=
  ⟨fun _ _ h ↦ h, ⟨fun _ _ h ↦ h, A.isEmbedding_incl⟩⟩

end SubtypeIneq

/-! ### Canonical extensional subsets (`univ`, `singleton`, `natOne`, `natTwo`, `diag`, empties) -/

namespace ExtSubset

/-- The total extensional subset `X_{=_X} := {x : X | x ≈ x}` of a Bishop set `X`. -/
def univ (X : Type u) [Setoid X] : ExtSubset X := ⟨{x : X | x ≈ x}, fun {_ y} _ _ ↦ Setoid.refl y⟩

theorem univ_def (X : Type u) [Setoid X] (x : X) : x ∈ univ X ↔ x ≈ x := Iff.rfl
@[simp] theorem mem_univ {X : Type u} [Setoid X] (x : X) : x ∈ univ X := Setoid.refl x
@[simp] theorem le_univ {X : Type u} [Setoid X] (A : ExtSubset X) : A ≤ univ X :=
  fun x _ ↦ mem_univ x
@[simp] theorem univ_le_iff {X : Type u} [Setoid X] {A : ExtSubset X} : univ X ≤ A ↔ A = univ X :=
  ⟨fun h ↦ le_antisymm (le_univ A) h, fun h ↦ h ▸ le_rfl⟩

/-- The extensional singleton `{x : X | x ≈ x₀}` generated by `x₀ : X`. -/
def singleton {X : Type u} [Setoid X] (x₀ : X) : ExtSubset X :=
  ⟨{x : X | x ≈ x₀}, fun hxy hx ↦ Setoid.trans (Setoid.symm hxy) hx⟩

theorem singleton_def {X : Type u} [Setoid X] (x₀ x : X) : x ∈ singleton x₀ ↔ x ≈ x₀ := Iff.rfl
@[simp, grind =]
theorem mem_singleton_iff {X : Type u} [Setoid X] {x₀ x : X} : x ∈ singleton x₀ ↔ x ≈ x₀ := Iff.rfl

/-- Every element belongs to its own extensional singleton. -/
theorem mem_singleton_self {X : Type u} [Setoid X] (x₀ : X) : x₀ ∈ singleton x₀ := Setoid.refl x₀

/-- Inclusion of an extensional singleton `{x₀}` in `A` is equivalent to `x₀ ∈ A`. -/
@[simp, grind =]
theorem singleton_le_iff {X : Type u} [Setoid X] {x₀ : X} {A : ExtSubset X} :
    singleton x₀ ≤ A ↔ x₀ ∈ A :=
  ⟨fun h ↦ h (mem_singleton_self x₀), fun hx₀ _ hx ↦ A.isExt (Setoid.symm hx) hx₀⟩

/-- Equivalent elements determine the same extensional singleton. -/
theorem singleton_congr {X : Type u} [Setoid X] {x y : X} (h : x ≈ y) :
    singleton x = singleton y := by
  ext z; exact ⟨fun hzx ↦ Setoid.trans hzx h, fun hzy ↦ Setoid.trans hzy (Setoid.symm h)⟩

/-- The canonical one-element extensional subset `𝟙 := {x ∈ ℕ | x = 0}` of `ℕ`. -/
def natOne : ExtSubset ℕ :=
  ⟨{n : ℕ | n ≈ 0}, fun hmn hm ↦ Setoid.trans (Setoid.symm hmn) hm⟩

theorem natOne_def (n : ℕ) : n ∈ natOne ↔ n = 0 := Iff.rfl
@[simp, grind =] theorem mem_natOne_iff (n : ℕ) : n ∈ natOne ↔ n = 0 := Iff.rfl

/-- The canonical two-element extensional subset `𝟚 := {x ∈ ℕ | x = 0 ∨ x = 1}` of `ℕ`. -/
def natTwo : ExtSubset ℕ :=
  ⟨{n : ℕ | n ≈ 0 ∨ n ≈ 1}, fun hmn hm ↦
    hm.elim (fun h0 ↦ Or.inl (Setoid.trans (Setoid.symm hmn) h0))
      (fun h1 ↦ Or.inr (Setoid.trans (Setoid.symm hmn) h1))⟩

theorem natTwo_def (n : ℕ) : n ∈ natTwo ↔ n = 0 ∨ n = 1 := Iff.rfl
@[simp, grind =] theorem mem_natTwo_iff (n : ℕ) : n ∈ natTwo ↔ n = 0 ∨ n = 1 := Iff.rfl

/-- The diagonal `D(X, =_X) := {(x, y) ∈ X × X | x ≈ y}` as an extensional subset of `X × X`. -/
def diag (X : Type u) [Setoid X] : ExtSubset (X × X) :=
  ⟨{p : X × X | p.1 ≈ p.2}, fun hpq hp ↦ Setoid.trans (Setoid.symm hpq.1) (Setoid.trans hp hpq.2)⟩

theorem diag_def (X : Type u) [Setoid X] (p : X × X) : p ∈ diag X ↔ p.1 ≈ p.2 := Iff.rfl
@[simp, grind =] theorem mem_diag_iff {X : Type u} [Setoid X] (p : X × X) :
    p ∈ diag X ↔ p.1 ≈ p.2 := Iff.rfl

/-- The weak empty subset `{x : X | ¬ (x ≈ x)}` of a Bishop set `X`. -/
def weakEmpty (X : Type u) [Setoid X] : ExtSubset X :=
  ⟨{x : X | ¬ (x ≈ x)}, fun _ hx ↦ False.elim (hx (Setoid.refl _))⟩

theorem weakEmpty_def (X : Type u) [Setoid X] (x : X) : x ∈ weakEmpty X ↔ ¬ (x ≈ x) := Iff.rfl
@[simp] theorem notMem_weakEmpty {X : Type u} [Setoid X] (x : X) : x ∉ weakEmpty X :=
  fun hx ↦ hx (Setoid.refl x)
@[simp] theorem weakEmpty_le {X : Type u} [Setoid X] (A : ExtSubset X) : weakEmpty X ≤ A :=
  fun x hx ↦ False.elim (notMem_weakEmpty x hx)

/-- The extensional empty subset `∅_X := {x : X | x ≠ᵢ x}` of a set with an extensional
inequality, proved extensional constructively via `IsExtIneq.ext` without Ex Falso. -/
def extEmpty (X : Type u) [Ineq X] [IsExtIneq X] : ExtSubset X :=
  ⟨{x : X | x ≠ᵢ x}, fun hxy hx ↦ IsExtIneq.ext hxy hxy hx⟩

theorem extEmpty_def (X : Type u) [Ineq X] [IsExtIneq X] (x : X) :
    x ∈ extEmpty X ↔ (x ≠ᵢ x) := Iff.rfl
@[simp] theorem notMem_extEmpty {X : Type u} [Ineq X] [IsExtIneq X] (x : X) : x ∉ extEmpty X :=
  Ineq.irrefl x
@[simp] theorem extEmpty_le {X : Type u} [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    extEmpty X ≤ A := fun x hx ↦ False.elim (Ineq.irrefl x hx)
@[simp] theorem le_extEmpty_iff {X : Type u} [Ineq X] [IsExtIneq X] {A : ExtSubset X} :
    A ≤ extEmpty X ↔ A = extEmpty X :=
  ⟨fun h ↦ le_antisymm h (extEmpty_le A), fun h ↦ h ▸ le_rfl⟩

/-- `extEmpty X` and `weakEmpty X` have the same elements. -/
theorem extEmpty_eq_weakEmpty (X : Type u) [Ineq X] [IsExtIneq X] : extEmpty X = weakEmpty X := by
  ext x; simp

/-- An extensional subset `A` of `X` is empty in the sense of `SetExtIneq` if `A ≤ extEmpty X`. -/
def IsEmpty {X : Type u} [Ineq X] [IsExtIneq X] (A : ExtSubset X) : Prop := A ≤ extEmpty X

theorem isEmpty_def {X : Type u} [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    A.IsEmpty ↔ A ≤ extEmpty X := Iff.rfl
@[simp, grind =]
theorem isEmpty_iff_eq_extEmpty {X : Type u} [Ineq X] [IsExtIneq X] {A : ExtSubset X} :
    A.IsEmpty ↔ A = extEmpty X := le_extEmpty_iff

/-! ### Operations on extensional subsets and complete lattice structure -/

section Operations

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Binary union `A ∪ B := {x : X | x ∈ A ∨ x ∈ B}` of extensional subsets. -/
def union [Setoid X] (A B : ExtSubset X) : ExtSubset X :=
  ⟨{x : X | x ∈ A ∨ x ∈ B},
   fun hxy hx ↦ hx.elim (fun ha ↦ Or.inl (A.isExt hxy ha)) (fun hb ↦ Or.inr (B.isExt hxy hb))⟩

theorem union_def [Setoid X] (A B : ExtSubset X) (x : X) :
    x ∈ A.union B ↔ x ∈ A ∨ x ∈ B := Iff.rfl
@[simp, grind =] theorem mem_union_iff [Setoid X] {A B : ExtSubset X} {x : X} :
    x ∈ A.union B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

/-- Binary intersection `A ∩ B := {x : X | x ∈ A ∧ x ∈ B}` of extensional subsets. -/
def inter [Setoid X] (A B : ExtSubset X) : ExtSubset X :=
  ⟨{x : X | x ∈ A ∧ x ∈ B}, fun hxy hx ↦ ⟨A.isExt hxy hx.1, B.isExt hxy hx.2⟩⟩

theorem inter_def [Setoid X] (A B : ExtSubset X) (x : X) : x ∈ A.inter B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
@[simp, grind =] theorem mem_inter_iff [Setoid X] {A B : ExtSubset X} {x : X} :
    x ∈ A.inter B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

/-- Relative difference `A - B := {x : X | x ∈ A ∧ x ∉ B}` of extensional subsets. -/
def sdiff [Setoid X] (A B : ExtSubset X) : ExtSubset X :=
  ⟨{x : X | x ∈ A ∧ x ∉ B},
   fun hxy hx ↦ ⟨A.isExt hxy hx.1, fun hyB ↦ hx.2 (B.isExt (Setoid.symm hxy) hyB)⟩⟩

theorem sdiff_def [Setoid X] (A B : ExtSubset X) (x : X) : x ∈ A.sdiff B ↔ x ∈ A ∧ x ∉ B := Iff.rfl
@[simp, grind =] theorem mem_sdiff_iff [Setoid X] {A B : ExtSubset X} {x : X} :
    x ∈ A.sdiff B ↔ x ∈ A ∧ x ∉ B := Iff.rfl

/-- `SDiff` (`\`) notation instance for `ExtSubset.sdiff`. -/
instance instSDiff [Setoid X] : SDiff (ExtSubset X) := ⟨sdiff⟩

theorem sdiff_eq [Setoid X] (A B : ExtSubset X) : A \ B = A.sdiff B := rfl
@[simp, grind =] theorem mem_sdiff_op [Setoid X] {A B : ExtSubset X} {x : X} :
    x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := Iff.rfl

/-- Set-indexed family of extensional subsets of `X` respecting index equivalence (`i ≈ j`). -/
abbrev Family (I : Type v) (X : Type u) [Setoid I] [Setoid X] : Type (max u v) :=
  SetoidFun I (ExtSubset X)

/-- Indexed union `⋃ i, A i := {x : X | ∃ i, x ∈ A i}` of extensional subsets. -/
def iUnion [Setoid X] {I : Sort v} (A : I → ExtSubset X) : ExtSubset X :=
  ⟨{x : X | ∃ i : I, x ∈ A i}, fun hxy ⟨i, hi⟩ ↦ ⟨i, (A i).isExt hxy hi⟩⟩

theorem iUnion_def [Setoid X] {I : Sort v} (A : I → ExtSubset X) (x : X) :
    x ∈ iUnion A ↔ ∃ i : I, x ∈ A i := Iff.rfl
@[simp, grind =] theorem mem_iUnion_iff [Setoid X] {I : Sort v} {A : I → ExtSubset X} {x : X} :
    x ∈ iUnion A ↔ ∃ i : I, x ∈ A i := Iff.rfl

/-- Indexed intersection `⋂ i, A i := {x : X | ∀ i, x ∈ A i}` of extensional subsets. -/
def iInter [Setoid X] {I : Sort v} (A : I → ExtSubset X) : ExtSubset X :=
  ⟨{x : X | ∀ i : I, x ∈ A i}, fun hxy hx i ↦ (A i).isExt hxy (hx i)⟩

theorem iInter_def [Setoid X] {I : Sort v} (A : I → ExtSubset X) (x : X) :
    x ∈ iInter A ↔ ∀ i : I, x ∈ A i := Iff.rfl
@[simp, grind =] theorem mem_iInter_iff [Setoid X] {I : Sort v} {A : I → ExtSubset X} {x : X} :
    x ∈ iInter A ↔ ∀ i : I, x ∈ A i := Iff.rfl

/-- Union `⋃ ℱ := {x : X | ∃ S ∈ ℱ, x ∈ S}` of an extensional collection `ℱ`. -/
def sUnion [Setoid X] (ℱ : ExtSubset (ExtSubset X)) : ExtSubset X :=
  ⟨{x : X | ∃ S ∈ ℱ, x ∈ S}, fun hxy ⟨S, hS, hx⟩ ↦ ⟨S, hS, S.isExt hxy hx⟩⟩

theorem sUnion_def [Setoid X] (ℱ : ExtSubset (ExtSubset X)) (x : X) :
    x ∈ sUnion ℱ ↔ ∃ S ∈ ℱ, x ∈ S := Iff.rfl
@[simp, grind =] theorem mem_sUnion_iff [Setoid X] {ℱ : ExtSubset (ExtSubset X)} {x : X} :
    x ∈ sUnion ℱ ↔ ∃ S ∈ ℱ, x ∈ S := Iff.rfl

/-- Intersection `⋂ ℱ := {x : X | ∀ S ∈ ℱ, x ∈ S}` of an extensional collection `ℱ`. -/
def sInter [Setoid X] (ℱ : ExtSubset (ExtSubset X)) : ExtSubset X :=
  ⟨{x : X | ∀ S ∈ ℱ, x ∈ S}, fun hxy hx S hS ↦ S.isExt hxy (hx S hS)⟩

theorem sInter_def [Setoid X] (ℱ : ExtSubset (ExtSubset X)) (x : X) :
    x ∈ sInter ℱ ↔ ∀ S ∈ ℱ, x ∈ S := Iff.rfl
@[simp, grind =] theorem mem_sInter_iff [Setoid X] {ℱ : ExtSubset (ExtSubset X)} {x : X} :
    x ∈ sInter ℱ ↔ ∀ S ∈ ℱ, x ∈ S := Iff.rfl

instance instMax [Setoid X] : Max (ExtSubset X) := ⟨union⟩
instance instMin [Setoid X] : Min (ExtSubset X) := ⟨inter⟩
instance instTop [Setoid X] : Top (ExtSubset X) := ⟨univ X⟩
instance instBot [Setoid X] : Bot (ExtSubset X) := ⟨weakEmpty X⟩

instance instSupSet [Setoid X] : SupSet (ExtSubset X) where
  sSup S := ⟨⋃ A ∈ S, (A : Set X), fun hxy hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨A, hAS, hxA⟩
    exact Set.mem_iUnion₂.mpr ⟨A, hAS, A.isExt hxy hxA⟩⟩

instance instInfSet [Setoid X] : InfSet (ExtSubset X) where
  sInf S := ⟨⋂ A ∈ S, (A : Set X), fun hxy hx ↦
    Set.mem_iInter₂.mpr fun A hAS ↦ A.isExt hxy (Set.mem_iInter₂.mp hx A hAS)⟩

/-- `CompleteLattice` structure on `ExtSubset X` induced by setwise unions and intersections. -/
instance instCompleteLattice [Setoid X] : CompleteLattice (ExtSubset X) :=
  SetLike.coe_injective.completeLattice _
    (fun {A B} ↦ (SetLike.coe_subset_coe (p := A) (q := B)).symm)
    (fun {A B} ↦ (SetLike.coe_ssubset_coe (p := A) (q := B)).symm)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ by change (⋃ A ∈ S, (A : Set X)) = ⨆ A ∈ S, (A : Set X); simp)
    (fun S ↦ by change (⋂ A ∈ S, (A : Set X)) = ⨅ A ∈ S, (A : Set X); simp)
    (Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_univ x⟩)
    (Set.ext fun x ↦ ⟨fun hx ↦ notMem_weakEmpty x hx, False.elim⟩)

@[simp, grind =] theorem mem_sup [Setoid X] {A B : ExtSubset X} {x : X} :
    x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl
@[simp, grind =] theorem mem_inf [Setoid X] {A B : ExtSubset X} {x : X} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
@[simp] theorem mem_top [Setoid X] (x : X) : x ∈ (⊤ : ExtSubset X) := mem_univ x
@[simp] theorem notMem_bot [Setoid X] (x : X) : x ∉ (⊥ : ExtSubset X) := notMem_weakEmpty x
@[simp, grind =] theorem mem_sSup [Setoid X] {S : Set (ExtSubset X)} {x : X} :
    x ∈ sSup S ↔ ∃ A ∈ S, x ∈ A := by change x ∈ ⋃ A ∈ S, (A : Set X) ↔ ∃ A ∈ S, x ∈ A; simp
@[simp, grind =] theorem mem_sInf [Setoid X] {S : Set (ExtSubset X)} {x : X} :
    x ∈ sInf S ↔ ∀ A ∈ S, x ∈ A := by
  change x ∈ ⋂ A ∈ S, (A : Set X) ↔ ∀ A ∈ S, x ∈ A; exact Set.mem_iInter₂
@[simp, grind =] theorem mem_iSup [Setoid X] {I : Sort*} {f : I → ExtSubset X} {x : X} :
    x ∈ ⨆ i, f i ↔ ∃ i, x ∈ f i := by simp [iSup]
@[simp, grind =] theorem mem_iInf [Setoid X] {I : Sort*} {f : I → ExtSubset X} {x : X} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [iInf]

theorem sup_eq_union [Setoid X] (A B : ExtSubset X) : A ⊔ B = A.union B := rfl
theorem inf_eq_inter [Setoid X] (A B : ExtSubset X) : A ⊓ B = A.inter B := rfl
theorem top_eq_univ [Setoid X] : (⊤ : ExtSubset X) = univ X := rfl
theorem bot_eq_weakEmpty [Setoid X] : (⊥ : ExtSubset X) = weakEmpty X := rfl

/-- Direct image `f(A) := {y : Y | ∃ x ∈ A, f x ≈ y}` of an extensional subset under `f`. -/
def image [Setoid X] [Setoid Y] (f : SetoidFun X Y) (A : ExtSubset X) : ExtSubset Y :=
  ⟨{y : Y | ∃ x ∈ A, f x ≈ y}, fun hyy' ⟨x, hxA, hfx⟩ ↦ ⟨x, hxA, Setoid.trans hfx hyy'⟩⟩

theorem image_def [Setoid X] [Setoid Y] (f : SetoidFun X Y) (A : ExtSubset X) (y : Y) :
    y ∈ image f A ↔ ∃ x ∈ A, f x ≈ y := Iff.rfl
@[simp, grind =] theorem mem_image_iff [Setoid X] [Setoid Y]
    {f : SetoidFun X Y} {A : ExtSubset X} {y : Y} :
    y ∈ image f A ↔ ∃ x ∈ A, f x ≈ y := Iff.rfl

/-- Inverse image `f⁻¹(C) := {x : X | ∃ y ∈ C, f x ≈ y}` of an extensional subset under `f`. -/
def preimage [Setoid X] [Setoid Y] (f : SetoidFun X Y) (C : ExtSubset Y) : ExtSubset X :=
  ⟨{x : X | ∃ y ∈ C, f x ≈ y}, fun hxx' ⟨y, hyC, hfx⟩ ↦
    ⟨y, hyC, Setoid.trans (f.map_equiv (Setoid.symm hxx')) hfx⟩⟩

theorem preimage_def [Setoid X] [Setoid Y] (f : SetoidFun X Y) (C : ExtSubset Y) (x : X) :
    x ∈ preimage f C ↔ ∃ y ∈ C, f x ≈ y := Iff.rfl

/-- By extensionality of `C`, `x ∈ f⁻¹(C)` holds if and only if `f x ∈ C`. -/
@[simp, grind =]
theorem mem_preimage_iff [Setoid X] [Setoid Y] {f : SetoidFun X Y} {C : ExtSubset Y} {x : X} :
    x ∈ preimage f C ↔ f x ∈ C :=
  ⟨fun ⟨_, hyC, hfx⟩ ↦ C.isExt (Setoid.symm hfx) hyC, fun hfxC ↦ ⟨f x, hfxC, Setoid.refl _⟩⟩

/-- Direct-image action `A ↦ f(A)` bundled as a `SetoidFun (ExtSubset X) (ExtSubset Y)`. -/
def imageMap [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    SetoidFun (ExtSubset X) (ExtSubset Y) where
  toFun := image f
  map_equiv hAB :=
    ⟨fun _ ⟨x, hxA, hfx⟩ ↦ ⟨x, hAB.1 hxA, hfx⟩, fun _ ⟨x, hxB, hfx⟩ ↦ ⟨x, hAB.2 hxB, hfx⟩⟩

theorem imageMap_def [Setoid X] [Setoid Y] (f : SetoidFun X Y) (A : ExtSubset X) :
    imageMap f A = image f A := rfl
@[simp, grind =] theorem imageMap_apply [Setoid X] [Setoid Y]
    (f : SetoidFun X Y) (A : ExtSubset X) : imageMap f A = image f A := rfl

/-- Preimage action `C ↦ f⁻¹(C)` bundled as a `SetoidFun (ExtSubset Y) (ExtSubset X)`. -/
def preimageMap [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    SetoidFun (ExtSubset Y) (ExtSubset X) where
  toFun := preimage f
  map_equiv hCD :=
    ⟨fun _ ⟨y, hyC, hfx⟩ ↦ ⟨y, hCD.1 hyC, hfx⟩, fun _ ⟨y, hyD, hfx⟩ ↦ ⟨y, hCD.2 hyD, hfx⟩⟩

theorem preimageMap_def [Setoid X] [Setoid Y] (f : SetoidFun X Y) (C : ExtSubset Y) :
    preimageMap f C = preimage f C := rfl
@[simp, grind =] theorem preimageMap_apply [Setoid X] [Setoid Y]
    (f : SetoidFun X Y) (C : ExtSubset Y) : preimageMap f C = preimage f C := rfl

/-- Product `A × C := {(x', y') ∈ X × Y | ∃ x ∈ A, ∃ y ∈ C, x' ≈ x ∧ y' ≈ y}`. -/
def prod [Setoid X] [Setoid Y] (A : ExtSubset X) (C : ExtSubset Y) : ExtSubset (X × Y) :=
  ⟨{p : X × Y | ∃ x ∈ A, ∃ y ∈ C, p.1 ≈ x ∧ p.2 ≈ y},
   fun hpq ⟨x, hxA, y, hyC, hpx, hpy⟩ ↦
     ⟨x, hxA, y, hyC, Setoid.trans (Setoid.symm hpq.1) hpx, Setoid.trans (Setoid.symm hpq.2) hpy⟩⟩

theorem prod_def [Setoid X] [Setoid Y] (A : ExtSubset X) (C : ExtSubset Y) (p : X × Y) :
    p ∈ A.prod C ↔ ∃ x ∈ A, ∃ y ∈ C, p.1 ≈ x ∧ p.2 ≈ y := Iff.rfl

/-- By extensionality of `A` and `C`, `p ∈ A.prod C` holds if and only if `p.1 ∈ A ∧ p.2 ∈ C`. -/
@[simp, grind =]
theorem mem_prod_iff [Setoid X] [Setoid Y] {A : ExtSubset X} {C : ExtSubset Y} {p : X × Y} :
    p ∈ A.prod C ↔ p.1 ∈ A ∧ p.2 ∈ C :=
  ⟨fun ⟨_, hxA, _, hyC, hpx, hpy⟩ ↦
    ⟨A.isExt (Setoid.symm hpx) hxA, C.isExt (Setoid.symm hpy) hyC⟩,
   fun ⟨hp1, hp2⟩ ↦ ⟨p.1, hp1, p.2, hp2, Setoid.refl p.1, Setoid.refl p.2⟩⟩

/-- The extensional inequality-complement `A^{≠_X} := {x : X | ∀ y ∈ A, x ≠ᵢ y}`, proved
extensional constructively via `IsExtIneq.ext` without Ex Falso. -/
def ineqCompl [Ineq X] [IsExtIneq X] (A : ExtSubset X) : ExtSubset X :=
  ⟨{x : X | ∀ y ∈ A, x ≠ᵢ y}, fun hxx' hx y hy ↦ IsExtIneq.ext hxx' (Setoid.refl y) (hx y hy)⟩

theorem ineqCompl_def [Ineq X] [IsExtIneq X] (A : ExtSubset X) (x : X) :
    x ∈ A.ineqCompl ↔ ∀ y ∈ A, x ≠ᵢ y := Iff.rfl
@[simp, grind =] theorem mem_ineqCompl_iff [Ineq X] [IsExtIneq X] {A : ExtSubset X} {x : X} :
    x ∈ A.ineqCompl ↔ ∀ y ∈ A, x ≠ᵢ y := Iff.rfl

/-- Membership in the inequality-complement of a singleton: `x ∈ {x₀}^{≠} ↔ x ≠ᵢ x₀`. -/
theorem mem_singleton_ineqCompl_iff [Ineq X] [IsExtIneq X] {x₀ x : X} :
    x ∈ (singleton x₀).ineqCompl ↔ (x ≠ᵢ x₀) :=
  ⟨fun h ↦ h x₀ (mem_singleton_self x₀),
   fun h _ hy ↦ IsExtIneq.ext (Setoid.refl x) (Setoid.symm hy) h⟩

/-- Antitonicity of the inequality-complement: `A ≤ B → B.ineqCompl ≤ A.ineqCompl`. -/
theorem ineqCompl_anti [Ineq X] [IsExtIneq X] {A B : ExtSubset X} (h : A ≤ B) :
    B.ineqCompl ≤ A.ineqCompl := fun _ hx y hy ↦ hx y (h hy)

/-- The logical (weak) complement `A^c := {x : X | ∀ a ∈ A, ¬ (x ≈ a)}`. -/
def compl [Setoid X] (A : ExtSubset X) : ExtSubset X :=
  ⟨{x : X | ∀ a ∈ A, ¬ (x ≈ a)}, fun hxy hx a ha hya ↦ hx a ha (Setoid.trans hxy hya)⟩

theorem compl_def [Setoid X] (A : ExtSubset X) (x : X) :
    x ∈ A.compl ↔ ∀ a ∈ A, ¬ (x ≈ a) := Iff.rfl

/-- By extensionality of `A`, `x ∈ A.compl` holds if and only if `x ∉ A`. -/
@[simp, grind =]
theorem mem_compl_iff [Setoid X] {A : ExtSubset X} {x : X} : x ∈ A.compl ↔ x ∉ A :=
  ⟨fun hx hxA ↦ hx x hxA (Setoid.refl x), fun hnxA _ ha hxa ↦ hnxA (A.isExt (Setoid.symm hxa) ha)⟩

/-- Antitonicity of the logical complement: `A ≤ B → B.compl ≤ A.compl`. -/
theorem compl_anti [Setoid X] {A B : ExtSubset X} (h : A ≤ B) : B.compl ≤ A.compl :=
  fun _ hx a ha ↦ hx a (h ha)

/-- Constructive double-complement inclusion `A ≤ A.compl.compl`. -/
theorem le_compl_compl [Setoid X] (A : ExtSubset X) : A ≤ A.compl.compl :=
  fun _ hx _ hb hxb ↦ hb _ hx (Setoid.symm hxb)

/-- Every inequality-complement is contained in the logical complement (`A^{≠_X} ≤ A^c`). -/
theorem ineqCompl_le_compl [Ineq X] [IsExtIneq X] (A : ExtSubset X) : A.ineqCompl ≤ A.compl :=
  fun _ hx a ha hxa ↦ Ineq.irrefl_of_equiv hxa (hx a ha)

/-- Canonical existential representation `A = {x : X | ∃ a ∈ A, x ≈ a}` of an extensional
subset. -/
theorem eq_existential_self [Setoid X] (A : ExtSubset X) :
    A = ⟨{x : X | ∃ a ∈ A, x ≈ a},
      fun hxy ⟨a, ha, hxa⟩ ↦ ⟨a, ha, Setoid.trans (Setoid.symm hxy) hxa⟩⟩ := by
  ext x; exact ⟨fun hx ↦ ⟨x, hx, Setoid.refl x⟩, fun ⟨_, ha, hxa⟩ ↦ A.isExt (Setoid.symm hxa) ha⟩

end Operations

/-! ### Image, preimage, and product calculus -/

section ImagePreimageProd

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Constructive (`MIN`) inclusion `f⁻¹(∅_Y) ≤ ∅_X` for strongly extensional `f`. -/
theorem preimage_extEmpty_le [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional) :
    preimage f (extEmpty Y) ≤ extEmpty X := by
  intro x hx
  rcases (preimage_def f (extEmpty Y) x).mp hx with ⟨y, hy, hfx⟩
  exact hf (IsExtIneq.ext (Setoid.symm hfx) (Setoid.symm hfx) hy)

/-- Constructive (`MIN`) inclusion `∅_X ≤ f⁻¹(∅_Y)` when `f` is an inequality-injection. -/
theorem extEmpty_le_preimage_extEmpty_of_isIneqInj [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsIneqInj) : extEmpty X ≤ preimage f (extEmpty Y) :=
  fun x hx ↦ (preimage_def f (extEmpty Y) x).mpr ⟨f x, hf hx, Setoid.refl (f x)⟩

/-- If `f : SetoidFun X Y` is strongly extensional, then `f⁻¹(∅_Y) = ∅_X`. -/
theorem preimage_extEmpty [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional) : preimage f (extEmpty Y) = extEmpty X :=
  le_antisymm (preimage_extEmpty_le hf) (extEmpty_le _)

/-- Constructive (`MIN`) inclusion `f(∅_X) ≤ ∅_Y` for an inequality-injection `f`. -/
theorem image_extEmpty_le [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsIneqInj) : image f (extEmpty X) ≤ extEmpty Y :=
  fun _ ⟨_, hx, hfx⟩ ↦ IsExtIneq.ext hfx hfx (hf hx)

/-- Constructive (`MIN`) inclusion `∅_Y ≤ f(∅_X)` for a strongly extensional surjection `f`. -/
theorem extEmpty_le_image_extEmpty_of_surj [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfsurj : f.IsSurjection) :
    extEmpty Y ≤ image f (extEmpty X) := fun y hy ↦
  let ⟨x, hx⟩ := hfsurj y
  ⟨x, hfse (IsExtIneq.ext (Setoid.symm hx) (Setoid.symm hx) hy), hx⟩

/-- If `f : SetoidFun X Y` is an inequality-injection, then `f(∅_X) = ∅_Y`. -/
theorem image_extEmpty [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsIneqInj) : image f (extEmpty X) = extEmpty Y :=
  le_antisymm (image_extEmpty_le hf) (extEmpty_le _)

/-- Preimage commutes with binary union: `f⁻¹(C ∪ D) = f⁻¹(C) ∪ f⁻¹(D)`. -/
theorem preimage_union [Setoid X] [Setoid Y] (f : SetoidFun X Y) (C D : ExtSubset Y) :
    preimage f (C.union D) = (preimage f C).union (preimage f D) := by ext x; simp

/-- Preimage commutes with binary intersection: `f⁻¹(C ∩ D) = f⁻¹(C) ∩ f⁻¹(D)`. -/
theorem preimage_inter [Setoid X] [Setoid Y] (f : SetoidFun X Y) (C D : ExtSubset Y) :
    preimage f (C.inter D) = (preimage f C).inter (preimage f D) := by ext x; simp

/-- Preimage commutes with arbitrary `sUnion`: `f⁻¹(⋃ ℋ) = ⋃ f⁻¹(ℋ)`. -/
theorem preimage_sUnion [Setoid X] [Setoid Y] (f : SetoidFun X Y) (ℋ : ExtSubset (ExtSubset Y)) :
    preimage f (sUnion ℋ) = sUnion (image (preimageMap f) ℋ) := by
  ext x
  constructor
  · intro hx; rcases mem_preimage_iff.mp hx with ⟨H, hH, hfxH⟩
    exact ⟨preimage f H, ⟨H, hH, Setoid.refl _⟩, mem_preimage_iff.mpr hfxH⟩
  · rintro ⟨A, ⟨H, hH, hHA⟩, hxA⟩
    have hpreEq : preimage f H = A := (equiv_iff_eq _ _).mp hHA
    exact mem_preimage_iff.mpr ⟨H, hH, mem_preimage_iff.mp (hpreEq ▸ hxA)⟩

/-- Preimage commutes with arbitrary `sInter` (including empty `ℋ`): `f⁻¹(⋂ ℋ) = ⋂ f⁻¹(ℋ)`. -/
theorem preimage_sInter [Setoid X] [Setoid Y] (f : SetoidFun X Y) (ℋ : ExtSubset (ExtSubset Y)) :
    preimage f (sInter ℋ) = sInter (image (preimageMap f) ℋ) := by
  ext x
  constructor
  · intro hx A ⟨H, hH, hHA⟩
    have hpreEq : preimage f H = A := (equiv_iff_eq _ _).mp hHA
    exact hpreEq ▸ mem_preimage_iff.mpr ((mem_preimage_iff.mp hx) H hH)
  · intro hx
    exact mem_preimage_iff.mpr fun H hH ↦
      mem_preimage_iff.mp (hx (preimage f H) ⟨H, hH, Setoid.refl _⟩)

/-- Direct image commutes with binary union: `f(A ∪ B) = f(A) ∪ f(B)`. -/
theorem image_union [Setoid X] [Setoid Y] (f : SetoidFun X Y) (A B : ExtSubset X) :
    image f (A.union B) = (image f A).union (image f B) := by
  ext y
  exact ⟨fun ⟨x, h, hfx⟩ ↦ h.elim (fun hA ↦ Or.inl ⟨x, hA, hfx⟩) (fun hB ↦ Or.inr ⟨x, hB, hfx⟩),
    fun h ↦ h.elim (fun ⟨x, hA, hfx⟩ ↦ ⟨x, Or.inl hA, hfx⟩)
      (fun ⟨x, hB, hfx⟩ ↦ ⟨x, Or.inr hB, hfx⟩)⟩

/-- Direct image of an intersection is contained in the intersection of direct images:
`f(A ∩ B) ≤ f(A) ∩ f(B)`. -/
theorem image_inter_le [Setoid X] [Setoid Y] (f : SetoidFun X Y) (A B : ExtSubset X) :
    image f (A.inter B) ≤ (image f A).inter (image f B) :=
  fun _ ⟨x, ⟨hxA, hxB⟩, hfx⟩ ↦ ⟨⟨x, hxA, hfx⟩, ⟨x, hxB, hfx⟩⟩

/-- Direct image commutes with arbitrary `sUnion`: `f(⋃ 𝒢) = ⋃ f(𝒢)`. -/
theorem image_sUnion [Setoid X] [Setoid Y] (f : SetoidFun X Y) (𝒢 : ExtSubset (ExtSubset X)) :
    image f (sUnion 𝒢) = sUnion (image (imageMap f) 𝒢) := by
  ext y
  constructor
  · rintro ⟨x, ⟨G, hG, hxG⟩, hfx⟩
    exact ⟨image f G, ⟨G, hG, Setoid.refl _⟩, ⟨x, hxG, hfx⟩⟩
  · rintro ⟨D, ⟨G, hG, hGD⟩, hyD⟩
    have himgEq : image f G = D := (equiv_iff_eq _ _).mp hGD
    rcases (himgEq ▸ hyD) with ⟨x, hxG, hfx⟩
    exact ⟨x, ⟨G, hG, hxG⟩, hfx⟩

/-- Direct image of `sInter` is contained in `sInter` of the direct images: `f(⋂ 𝒢) ≤ ⋂ f(𝒢)`. -/
theorem image_sInter_le [Setoid X] [Setoid Y] (f : SetoidFun X Y) (𝒢 : ExtSubset (ExtSubset X)) :
    image f (sInter 𝒢) ≤ sInter (image (imageMap f) 𝒢) := by
  rintro y ⟨x, hx, hfx⟩ D ⟨G, hG, hGD⟩
  have himgEq : image f G = D := (equiv_iff_eq _ _).mp hGD
  exact himgEq ▸ ⟨x, hx G hG, hfx⟩

/-- Unit of the image–preimage Galois connection: `A ≤ f⁻¹(f(A))`. -/
theorem le_preimage_image [Setoid X] [Setoid Y] (f : SetoidFun X Y) (A : ExtSubset X) :
    A ≤ preimage f (image f A) := fun x hxA ↦ mem_preimage_iff.mpr ⟨x, hxA, Setoid.refl (f x)⟩

/-- Counit of the image–preimage Galois connection: `f(f⁻¹(C)) ≤ C`. -/
theorem image_preimage_le [Setoid X] [Setoid Y] (f : SetoidFun X Y) (C : ExtSubset Y) :
    image f (preimage f C) ≤ C := fun _ ⟨_, hx, hfx⟩ ↦ C.isExt hfx (mem_preimage_iff.mp hx)

/-- Frobenius reciprocity for extensional subsets: `f(f⁻¹(C) ∩ A) = C ∩ f(A)`. -/
theorem image_preimage_inter [Setoid X] [Setoid Y] (f : SetoidFun X Y)
    (C : ExtSubset Y) (A : ExtSubset X) :
    image f ((preimage f C).inter A) = C.inter (image f A) := by
  ext y
  exact ⟨fun ⟨x, ⟨hxC, hxA⟩, hfx⟩ ↦ ⟨C.isExt hfx (mem_preimage_iff.mp hxC), ⟨x, hxA, hfx⟩⟩,
    fun ⟨hyC, ⟨x, hxA, hfx⟩⟩ ↦
      ⟨x, ⟨mem_preimage_iff.mpr (C.isExt (Setoid.symm hfx) hyC), hxA⟩, hfx⟩⟩

/-- Image of a preimage equals its intersection with the range `f(X)`: `f(f⁻¹(C)) = C ∩ f(X)`. -/
theorem image_preimage_eq_inter_image_univ [Setoid X] [Setoid Y] (f : SetoidFun X Y)
    (C : ExtSubset Y) : image f (preimage f C) = C.inter (image f (univ X)) := by
  have hinter : (preimage f C).inter (univ X) = preimage f C := by ext x; simp
  rw [← image_preimage_inter, hinter]

/-- Product distributes over binary union on the right: `A × (C ∪ D) = (A × C) ∪ (A × D)`. -/
theorem prod_union [Setoid X] [Setoid Y] (A : ExtSubset X) (C D : ExtSubset Y) :
    A.prod (C.union D) = (A.prod C).union (A.prod D) := by ext p; simp [and_or_left]

/-- Product distributes over binary union on the left: `(A ∪ B) × C = (A × C) ∪ (B × C)`. -/
theorem union_prod [Setoid X] [Setoid Y] (A B : ExtSubset X) (C : ExtSubset Y) :
    (A.union B).prod C = (A.prod C).union (B.prod C) := by ext p; simp [or_and_right]

/-- Product distributes over binary intersection: `A × (C ∩ D) = (A × C) ∩ (A × D)`. -/
theorem prod_inter [Setoid X] [Setoid Y] (A : ExtSubset X) (C D : ExtSubset Y) :
    A.prod (C.inter D) = (A.prod C).inter (A.prod D) := by
  ext p; simp only [mem_prod_iff, mem_inter_iff]
  exact ⟨fun ⟨hA, hC, hD⟩ ↦ ⟨⟨hA, hC⟩, ⟨hA, hD⟩⟩, fun ⟨⟨hA, hC⟩, ⟨_, hD⟩⟩ ↦ ⟨hA, hC, hD⟩⟩

/-- Product distributes over relative difference: `A × (C - D) = (A × C) - (A × D)`. -/
theorem prod_sdiff [Setoid X] [Setoid Y] (A : ExtSubset X) (C D : ExtSubset Y) :
    A.prod (C.sdiff D) = (A.prod C).sdiff (A.prod D) := by
  ext p; simp only [mem_prod_iff, mem_sdiff_iff]
  exact ⟨fun ⟨hA, hC, hnD⟩ ↦ ⟨⟨hA, hC⟩, fun ⟨_, hD⟩ ↦ hnD hD⟩,
    fun ⟨⟨hA, hC⟩, hnAD⟩ ↦ ⟨hA, hC, fun hD ↦ hnAD ⟨hA, hD⟩⟩⟩

/-- `A = f⁻¹(f(A))` holds for every extensional subset `A` of `X` iff `f` is an embedding. -/
theorem forall_eq_preimage_image_iff_isEmbedding [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    (∀ A : ExtSubset X, A = preimage f (image f A)) ↔ f.IsEmbedding := by
  rw [SetoidFun.isEmbedding_def]
  constructor
  · intro h x x' hfx
    have hmem : x' ∈ singleton x := by
      rw [h (singleton x), mem_preimage_iff, mem_image_iff]
      exact ⟨x, mem_singleton_self x, hfx⟩
    exact Setoid.symm (mem_singleton_iff.mp hmem)
  · intro hf A
    refine le_antisymm (le_preimage_image f A) fun x hx ↦ ?_
    rcases mem_preimage_iff.mp hx with ⟨a, haA, hfa⟩
    exact A.isExt (hf hfa) haA

/-- `C = f(f⁻¹(C))` holds for every extensional subset `C` of `Y` iff `f` is a surjection. -/
theorem forall_eq_image_preimage_iff_isSurjection [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    (∀ C : ExtSubset Y, C = image f (preimage f C)) ↔ f.IsSurjection := by
  rw [SetoidFun.isSurjection_def]
  constructor
  · intro h y
    have hy : y ∈ image f (preimage f (univ Y)) := by rw [← h (univ Y)]; exact mem_univ y
    rcases hy with ⟨x, _, hfx⟩; exact ⟨x, hfx⟩
  · intro hf C
    refine le_antisymm (fun y hyC ↦ ?_) (image_preimage_le f C)
    rcases hf y with ⟨x, hfx⟩
    exact ⟨x, mem_preimage_iff.mpr (C.isExt (Setoid.symm hfx) hyC), hfx⟩

/-- `f(A ∩ B) = f(A) ∩ f(B)` holds for all extensional subsets `A, B` of `X` iff `f` is an
embedding. -/
theorem forall_image_inter_eq_iff_isEmbedding [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    (∀ A B : ExtSubset X, image f (A.inter B) = (image f A).inter (image f B)) ↔ f.IsEmbedding := by
  rw [SetoidFun.isEmbedding_def]
  constructor
  · intro h x x' hfx
    have hmem : f x' ∈ (image f (singleton x)).inter (image f (singleton x')) :=
      ⟨⟨x, mem_singleton_self x, hfx⟩, ⟨x', mem_singleton_self x', Setoid.refl (f x')⟩⟩
    rw [← h (singleton x) (singleton x')] at hmem
    rcases hmem with ⟨z, ⟨hzx, hzx'⟩, _⟩
    exact Setoid.trans (Setoid.symm hzx) hzx'
  · intro hf A B
    refine le_antisymm (image_inter_le f A B) ?_
    rintro y ⟨⟨a, haA, hfa⟩, ⟨b, hbB, hfb⟩⟩
    exact ⟨a, ⟨haA, B.isExt (Setoid.symm (hf (Setoid.trans hfa (Setoid.symm hfb)))) hbB⟩, hfa⟩

/-- For any embedding `f` and any (possibly empty) extensional collection `𝒢` of extensional
subsets of `X`, `f(⋂ 𝒢) = f(X) ∩ ⋂ f(𝒢)`. -/
theorem image_sInter_eq_inter_image_univ_of_isEmbedding [Setoid X] [Setoid Y]
    {f : SetoidFun X Y} (hf : f.IsEmbedding) (𝒢 : ExtSubset (ExtSubset X)) :
    image f (sInter 𝒢) = (image f (univ X)).inter (sInter (image (imageMap f) 𝒢)) := by
  refine le_antisymm
    (fun y hy ↦ ⟨by rcases hy with ⟨x, _, hfx⟩; exact ⟨x, mem_univ x, hfx⟩,
      image_sInter_le f 𝒢 hy⟩) ?_
  rintro y ⟨⟨x, _, hfx⟩, hyInter⟩
  refine ⟨x, fun G hG ↦ ?_, hfx⟩
  rcases hyInter (image f G) ⟨G, hG, Setoid.refl _⟩ with ⟨x', hx'G, hfx'⟩
  exact G.isExt (hf (Setoid.trans hfx' (Setoid.symm hfx))) hx'G

/-- If `f` is an embedding and `𝒢` is an inhabited extensional subset of `ExtSubset X`, then
`f(⋂ 𝒢) = ⋂ f(𝒢)`. -/
theorem image_sInter_of_isEmbedding [Setoid X] [Setoid Y]
    {f : SetoidFun X Y} (hf : f.IsEmbedding) (𝒢 : ExtSubset (ExtSubset X)) (h𝒢 : ∃ G, G ∈ 𝒢) :
    image f (sInter 𝒢) = sInter (image (imageMap f) 𝒢) := by
  rw [image_sInter_eq_inter_image_univ_of_isEmbedding hf 𝒢]
  rcases h𝒢 with ⟨G₀, hG₀⟩
  ext y; simp only [mem_inter_iff]
  refine ⟨fun h ↦ h.2, fun hy ↦ ⟨?_, hy⟩⟩
  rcases hy (image f G₀) ⟨G₀, hG₀, Setoid.refl _⟩ with ⟨x, _, hfx⟩
  exact ⟨x, mem_univ x, hfx⟩

/-- Preimage is contravariant under composition: `(g ∘ f)⁻¹(H) = f⁻¹(g⁻¹(H))`. -/
theorem preimage_comp [Setoid X] [Setoid Y] [Setoid Z]
    (g : SetoidFun Y Z) (f : SetoidFun X Y) (H : ExtSubset Z) :
    preimage (g.comp f) H = preimage f (preimage g H) := by ext x; simp

/-- Direct image is covariant under composition: `(g ∘ f)(A) = g(f(A))`. -/
theorem image_comp [Setoid X] [Setoid Y] [Setoid Z]
    (g : SetoidFun Y Z) (f : SetoidFun X Y) (A : ExtSubset X) :
    image (g.comp f) A = image g (image f A) := by
  ext z
  exact ⟨fun ⟨x, hxA, hgfx⟩ ↦ ⟨f x, ⟨x, hxA, Setoid.refl (f x)⟩, hgfx⟩,
    fun ⟨y, ⟨x, hxA, hfx⟩, hgy⟩ ↦ ⟨x, hxA, Setoid.trans (g.map_equiv hfx) hgy⟩⟩

end ImagePreimageProd

end ExtSubset

/-- Counterexample when `𝒢` is empty and `f` is not surjective: for the strongly extensional
strong injection `f : Unit → Bool` (`() ↦ false`) in `SetExtIneq` and `𝒢 = ∅`,
`f(⋂ 𝒢) ≠ ⋂ f(𝒢)` since `true ∈ ⋂ f(𝒢)` while `true ∉ f(⋂ 𝒢)`. -/
theorem not_image_sInter_of_empty_without_surjection :
    let _ : Ineq Unit := Ineq.ofEq Unit
    let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
    ∃ (f : SetoidFun Unit Bool) (𝒢 : ExtSubset (ExtSubset Unit)),
      f.IsStronglyExtensional ∧ f.IsStrongInj ∧
      ExtSubset.image f (ExtSubset.sInter 𝒢) ≠
        ExtSubset.sInter (ExtSubset.image (ExtSubset.imageMap f) 𝒢) := by
  let _ : Ineq Unit := Ineq.ofEq Unit
  let _ : IsExtIneq Unit := isExtIneq_ofEq Unit
  let f : SetoidFun Unit Bool := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  let 𝒢 : ExtSubset (ExtSubset Unit) := ExtSubset.weakEmpty (ExtSubset Unit)
  refine ⟨f, 𝒢, fun _ _ h ↦ False.elim (Ineq.irrefl false h),
    ⟨fun _ _ h ↦ False.elim (h rfl), fun _ _ _ ↦ rfl⟩, ?_⟩
  intro heq
  have htrue : true ∈ ExtSubset.sInter (ExtSubset.image (ExtSubset.imageMap f) 𝒢) :=
    fun D ⟨G, hG, _⟩ ↦ False.elim (ExtSubset.notMem_weakEmpty G hG)
  rw [← heq] at htrue
  rcases htrue with ⟨_, _, hfalse⟩; cases hfalse

/-! ### Inequality-complement calculus -/

namespace ExtSubset

section IneqComplCalculus

variable {X : Type u} {Y : Type v}

/-- Constructive (`MIN`) inclusion `X^{≠_X} ≤ ∅_X`, proved without `Ineq.irrefl`. -/
theorem univ_ineqCompl_le_extEmpty [Ineq X] [IsExtIneq X] : (univ X).ineqCompl ≤ extEmpty X :=
  fun x hx ↦ hx x (mem_univ x)

/-- Constructive (`MIN`) inclusion `∅_X ≤ X^{≠_X}` under apartness, without `Ineq.irrefl`. -/
theorem extEmpty_le_univ_ineqCompl_of_apartness [Ineq X] [IsExtIneq X] [IsApartness X] :
    extEmpty X ≤ (univ X).ineqCompl := fun _ hx' x _ ↦
  (IsCotransIneq.cotrans hx' x).elim IsSymmIneq.symm IsSymmIneq.symm

/-- Constructive (`MIN`) inclusion `∅_X ≤ X^{≠_X}` under discreteness, without `Ineq.irrefl`. -/
theorem extEmpty_le_univ_ineqCompl_of_discrete [Ineq X] [IsExtIneq X] [IsDiscreteIneq X] :
    extEmpty X ≤ (univ X).ineqCompl := fun x' hx' x _ ↦
  (IsDiscreteIneq.discrete x' x).elim (fun h ↦ IsExtIneq.ext (Setoid.refl x') h hx') fun h ↦ h

/-- Intuitionistic (`INT`) inclusion `∅_X ≤ X^{≠_X}` via `Ineq.irrefl`. -/
theorem extEmpty_le_univ_ineqCompl [Ineq X] [IsExtIneq X] : extEmpty X ≤ (univ X).ineqCompl :=
  extEmpty_le _

/-- In `SetExtIneq`, `X^{≠_X} = ∅_X`. -/
@[simp] theorem univ_ineqCompl_eq_extEmpty [Ineq X] [IsExtIneq X] :
    (univ X).ineqCompl = extEmpty X :=
  le_antisymm univ_ineqCompl_le_extEmpty extEmpty_le_univ_ineqCompl

/-- Constructive (`MIN`) inclusion `∅_X^{≠_X} ≤ X`. -/
theorem extEmpty_ineqCompl_le_univ [Ineq X] [IsExtIneq X] : (extEmpty X).ineqCompl ≤ univ X :=
  le_univ _

/-- Constructive (`MIN`) inclusion `X ≤ ∅_X^{≠_X}` under apartness, without `Ineq.irrefl`. -/
theorem univ_le_extEmpty_ineqCompl_of_apartness [Ineq X] [IsExtIneq X] [IsApartness X] :
    univ X ≤ (extEmpty X).ineqCompl := fun x _ _ hy ↦
  (IsCotransIneq.cotrans hy x).elim (fun h ↦ h) (fun h ↦ h)

/-- Constructive (`MIN`) inclusion `X ≤ ∅_X^{≠_X}` under discreteness, without `Ineq.irrefl`. -/
theorem univ_le_extEmpty_ineqCompl_of_discrete [Ineq X] [IsExtIneq X] [IsDiscreteIneq X] :
    univ X ≤ (extEmpty X).ineqCompl := fun x _ y hy ↦
  (IsDiscreteIneq.discrete x y).elim (fun h ↦ IsExtIneq.ext (Setoid.symm h) (Setoid.refl y) hy)
    fun h ↦ h

/-- Intuitionistic (`INT`) inclusion `X ≤ ∅_X^{≠_X}` via `Ineq.irrefl`. -/
theorem univ_le_extEmpty_ineqCompl [Ineq X] [IsExtIneq X] : univ X ≤ (extEmpty X).ineqCompl :=
  fun _ _ y hy ↦ False.elim (Ineq.irrefl y hy)

/-- In `SetExtIneq`, `∅_X^{≠_X} = X`. -/
@[simp] theorem extEmpty_ineqCompl_eq_univ [Ineq X] [IsExtIneq X] :
    (extEmpty X).ineqCompl = univ X :=
  le_antisymm extEmpty_ineqCompl_le_univ univ_le_extEmpty_ineqCompl

/-- De Morgan law `(⋃ i, A i)^{≠_X} = ⋂ i, (A i)^{≠_X}` (no symmetry needed). -/
theorem iUnion_ineqCompl [Ineq X] [IsExtIneq X] {I : Sort v} (A : I → ExtSubset X) :
    (iUnion A).ineqCompl = iInter (fun i ↦ (A i).ineqCompl) := by
  ext x; simp only [mem_ineqCompl_iff, mem_iUnion_iff, mem_iInter_iff]
  exact ⟨fun h i y hy ↦ h y ⟨i, hy⟩, fun h y ⟨i, hy⟩ ↦ h i y hy⟩

/-- Binary union inequality-complement law `(A ∪ B)^{≠_X} = A^{≠_X} ∩ B^{≠_X}`. -/
theorem union_ineqCompl [Ineq X] [IsExtIneq X] (A B : ExtSubset X) :
    (A.union B).ineqCompl = A.ineqCompl.inter B.ineqCompl := by
  ext x; simp only [mem_ineqCompl_iff, mem_union_iff, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩,
    fun ⟨hA, hB⟩ y hy ↦ hy.elim (hA y) (hB y)⟩

/-- Union of inequality-complements is contained in the inequality-complement of the intersection:
`⋃ i, (A i)^{≠_X} ≤ (⋂ i, A i)^{≠_X}` (no symmetry or inhabitedness needed). -/
theorem iUnion_ineqCompl_le_iInter_ineqCompl [Ineq X] [IsExtIneq X] {I : Sort v}
    (A : I → ExtSubset X) : iUnion (fun i ↦ (A i).ineqCompl) ≤ (iInter A).ineqCompl :=
  fun _ ⟨i, hi⟩ y hy ↦ hi y (hy i)

/-- Under a symmetric extensional inequality, `A ≤ B^{≠_X} ↔ B ≤ A^{≠_X}`. -/
theorem le_ineqCompl_iff [Ineq X] [IsExtIneq X] [IsSymmIneq X] {A B : ExtSubset X} :
    A ≤ B.ineqCompl ↔ B ≤ A.ineqCompl :=
  ⟨fun h _ hb _ ha ↦ IsSymmIneq.symm (h ha _ hb), fun h _ ha _ hb ↦ IsSymmIneq.symm (h hb _ ha)⟩

/-- Under a symmetric extensional inequality, `A ≤ (A^{≠_X})^{≠_X}`. -/
theorem le_ineqCompl_ineqCompl [Ineq X] [IsExtIneq X] [IsSymmIneq X] (A : ExtSubset X) :
    A ≤ A.ineqCompl.ineqCompl := le_ineqCompl_iff.mp le_rfl

/-- Under a symmetric extensional inequality, `A^{≠_X} = ((A^{≠_X})^{≠_X})^{≠_X}`. -/
theorem ineqCompl_ineqCompl_ineqCompl [Ineq X] [IsExtIneq X] [IsSymmIneq X] (A : ExtSubset X) :
    A.ineqCompl = A.ineqCompl.ineqCompl.ineqCompl :=
  le_antisymm (le_ineqCompl_ineqCompl A.ineqCompl) (ineqCompl_anti (le_ineqCompl_ineqCompl A))

/-- If `f : SetoidFun X Y` is strongly extensional, then `f⁻¹(C^{≠_Y}) ≤ (f⁻¹(C))^{≠_X}`. -/
theorem preimage_ineqCompl_le [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional) (C : ExtSubset Y) :
    preimage f C.ineqCompl ≤ (preimage f C).ineqCompl :=
  fun _ hx _ hx' ↦ hf (mem_preimage_iff.mp hx (f _) (mem_preimage_iff.mp hx'))

/-- If `f : SetoidFun X Y` is an inequality-injection and a surjection, then
`(f⁻¹(C))^{≠_X} ≤ f⁻¹(C^{≠_Y})`. -/
theorem ineqCompl_preimage_le [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfinj : f.IsIneqInj) (hfsurj : f.IsSurjection) (C : ExtSubset Y) :
    (preimage f C).ineqCompl ≤ preimage f C.ineqCompl := by
  intro x hx; refine mem_preimage_iff.mpr fun y hyC ↦ ?_
  rcases hfsurj y with ⟨x', hfx'⟩
  exact IsExtIneq.ext (Setoid.refl (f x)) hfx'
    (hfinj (hx x' (mem_preimage_iff.mpr (C.isExt (Setoid.symm hfx') hyC))))

/-- If `f` is a strongly extensional surjective inequality-injection, then
`f⁻¹(C^{≠_Y}) = (f⁻¹(C))^{≠_X}`. -/
theorem preimage_ineqCompl_eq [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfinj : f.IsIneqInj)
    (hfsurj : f.IsSurjection) (C : ExtSubset Y) :
    preimage f C.ineqCompl = (preimage f C).ineqCompl :=
  le_antisymm (preimage_ineqCompl_le hfse C) (ineqCompl_preimage_le hfinj hfsurj C)

/-- If `f : SetoidFun X Y` is an inequality-injection, then `f(A^{≠_X}) ≤ (f(A))^{≠_Y}`. -/
theorem image_ineqCompl_le [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsIneqInj) (A : ExtSubset X) :
    image f A.ineqCompl ≤ (image f A).ineqCompl := by
  rintro _ ⟨x, hx, hfx⟩ _ ⟨a, ha, hfa⟩; exact IsExtIneq.ext hfx hfa (hf (hx a ha))

/-- If `f : SetoidFun X Y` is a strongly extensional surjection, then
`(f(A))^{≠_Y} ≤ f(A^{≠_X})`. -/
theorem ineqCompl_image_le [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfsurj : f.IsSurjection)
    (A : ExtSubset X) : (image f A).ineqCompl ≤ image f A.ineqCompl := by
  intro y hy; rcases hfsurj y with ⟨x, hfx⟩
  refine ⟨x, fun a ha ↦ ?_, hfx⟩
  exact hfse (IsExtIneq.ext (Setoid.symm hfx) (Setoid.refl (f a))
    (hy (f a) ⟨a, ha, Setoid.refl (f a)⟩))

/-- If `f` is a strongly extensional surjective inequality-injection, then
`f(A^{≠_X}) = (f(A))^{≠_Y}`. -/
theorem image_ineqCompl_eq [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hfse : f.IsStronglyExtensional) (hfinj : f.IsIneqInj)
    (hfsurj : f.IsSurjection) (A : ExtSubset X) :
    image f A.ineqCompl = (image f A).ineqCompl :=
  le_antisymm (image_ineqCompl_le hfinj A) (ineqCompl_image_le hfse hfsurj A)

end IneqComplCalculus

end ExtSubset

@[instance_reducible]
private def asymBoolIneq : Ineq Bool where
  r := Eq
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  ineq a b := a = false ∧ b = true
  irrefl_of_equiv := by rintro a b rfl ⟨rfl, h⟩; cases h

private theorem isExtIneq_asymBool : @IsExtIneq Bool asymBoolIneq :=
  @IsExtIneq.mk Bool asymBoolIneq fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h

/-- Sharpness counterexample without `IsSymmIneq`: on `Bool` with `a ≠ᵢ b :⇔ a = false ∧ b = true`,
`A = {false}` and `B = {true}` satisfy `A ≤ B^{≠_X}` yet `¬ (B ≤ A^{≠_X})`. -/
theorem not_le_ineqCompl_symm_without_symm :
    ∃ (iB : Ineq Bool) (hExt : @IsExtIneq Bool iB)
      (A B : @ExtSubset Bool iB.toSetoid),
      A ≤ @ExtSubset.ineqCompl Bool iB hExt B ∧
      ¬ (B ≤ @ExtSubset.ineqCompl Bool iB hExt A) := by
  let A : @ExtSubset Bool asymBoolIneq.toSetoid :=
    @ExtSubset.singleton Bool asymBoolIneq.toSetoid false
  let B : @ExtSubset Bool asymBoolIneq.toSetoid :=
    @ExtSubset.singleton Bool asymBoolIneq.toSetoid true
  refine ⟨asymBoolIneq, isExtIneq_asymBool, A, B, fun _ hx _ hy ↦ ⟨hx, hy⟩, fun hBA ↦ ?_⟩
  have hcontra : true = false ∧ false = true :=
    hBA (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true) false
      (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid false)
  cases hcontra.1

/-- Sharpness counterexample without `IsSymmIneq`: on `Bool` with `a ≠ᵢ b :⇔ a = false ∧ b = true`,
`A = {true}` fails both `A ≤ (A^{≠_X})^{≠_X}` and `A^{≠_X} = ((A^{≠_X})^{≠_X})^{≠_X}`. -/
theorem not_le_double_ineqCompl_without_symm :
    ∃ (iB : Ineq Bool) (hExt : @IsExtIneq Bool iB)
      (A : @ExtSubset Bool iB.toSetoid),
      ¬ (A ≤ @ExtSubset.ineqCompl Bool iB hExt (@ExtSubset.ineqCompl Bool iB hExt A)) ∧
      @ExtSubset.ineqCompl Bool iB hExt A ≠
        @ExtSubset.ineqCompl Bool iB hExt
          (@ExtSubset.ineqCompl Bool iB hExt (@ExtSubset.ineqCompl Bool iB hExt A)) := by
  let A : @ExtSubset Bool asymBoolIneq.toSetoid :=
    @ExtSubset.singleton Bool asymBoolIneq.toSetoid true
  refine ⟨asymBoolIneq, isExtIneq_asymBool, A, ?_, ?_⟩
  · intro hle
    have hcontra : true = false ∧ false = true :=
      hle (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true) false
        (fun _ hy ↦ ⟨rfl, hy⟩)
    cases hcontra.1
  · intro heq
    have htrue3 : true ∈ @ExtSubset.ineqCompl Bool asymBoolIneq isExtIneq_asymBool
        (@ExtSubset.ineqCompl Bool asymBoolIneq isExtIneq_asymBool
          (@ExtSubset.ineqCompl Bool asymBoolIneq isExtIneq_asymBool A)) := fun z hz ↦
      False.elim (by have h := hz false (fun _ hy ↦ ⟨rfl, hy⟩); cases h.2)
    rw [← heq] at htrue3
    have hcontra : true = false ∧ true = true :=
      htrue3 true (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true)
    cases hcontra.1

/-! ### Tightness, stability, cotightness, and metric open balls -/

namespace ExtSubset

section TightAndStable

variable {X : Type u}

/-- An extensional subset `A` is `1`-tight if `A^c ≤ A^{≠_X}`. -/
def IsOneTight [Ineq X] [IsExtIneq X] (A : ExtSubset X) : Prop := A.compl ≤ A.ineqCompl

theorem isOneTight_def [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    A.IsOneTight ↔ A.compl ≤ A.ineqCompl := Iff.rfl

/-- Since `A^{≠_X} ≤ A^c` always holds, `A` is `1`-tight iff `A^{≠_X} = A^c`. -/
theorem isOneTight_iff_ineqCompl_eq_compl [Ineq X] [IsExtIneq X] {A : ExtSubset X} :
    A.IsOneTight ↔ A.ineqCompl = A.compl :=
  ⟨fun h ↦ le_antisymm (ineqCompl_le_compl A) h,
   fun h ↦ by change A.compl ≤ A.ineqCompl; rw [h]⟩

/-- An extensional subset `A` is `0`-tight if `(A^{≠_X})^c ≤ A`. -/
def IsZeroTight [Ineq X] [IsExtIneq X] (A : ExtSubset X) : Prop := A.ineqCompl.compl ≤ A

theorem isZeroTight_def [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    A.IsZeroTight ↔ A.ineqCompl.compl ≤ A := Iff.rfl

/-- Pointwise characterization of `0`-tightness: `∀ x, ¬ (∀ a ∈ A, x ≠ᵢ a) → x ∈ A`. -/
theorem isZeroTight_iff_forall [Ineq X] [IsExtIneq X] {A : ExtSubset X} :
    A.IsZeroTight ↔ ∀ x : X, ¬ (∀ a ∈ A, x ≠ᵢ a) → x ∈ A := by
  simp only [isZeroTight_def, le_iff, mem_compl_iff, mem_ineqCompl_iff]

/-- An extensional subset `A` is `≠_X`-stable if `(A^{≠_X})^{≠_X} ≤ A`. -/
def IsIneqStable [Ineq X] [IsExtIneq X] (A : ExtSubset X) : Prop := A.ineqCompl.ineqCompl ≤ A

theorem isIneqStable_def [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    A.IsIneqStable ↔ A.ineqCompl.ineqCompl ≤ A := Iff.rfl

/-- An extensional subset `A` is `¬`-stable if `(A^c)^c ≤ A`. -/
def IsNegStable [Setoid X] (A : ExtSubset X) : Prop := A.compl.compl ≤ A

theorem isNegStable_def [Setoid X] (A : ExtSubset X) :
    A.IsNegStable ↔ A.compl.compl ≤ A := Iff.rfl

/-- An extensional subset `A` is left-cotight if `A ≤ (A^c)^{≠_X}`. -/
def IsLeftCotight [Ineq X] [IsExtIneq X] (A : ExtSubset X) : Prop := A ≤ A.compl.ineqCompl

theorem isLeftCotight_def [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    A.IsLeftCotight ↔ A ≤ A.compl.ineqCompl := Iff.rfl

/-- An extensional subset `A` is right-cotight if `(A^c)^{≠_X} ≤ A`. -/
def IsRightCotight [Ineq X] [IsExtIneq X] (A : ExtSubset X) : Prop := A.compl.ineqCompl ≤ A

theorem isRightCotight_def [Ineq X] [IsExtIneq X] (A : ExtSubset X) :
    A.IsRightCotight ↔ A.compl.ineqCompl ≤ A := Iff.rfl

/-- The extensional empty subset `∅_X` is `1`-tight. -/
theorem isOneTight_extEmpty [Ineq X] [IsExtIneq X] : (extEmpty X).IsOneTight :=
  fun _ _ y hy ↦ False.elim (Ineq.irrefl y hy)

/-- The total extensional subset `univ X` is `1`-tight in every `SetExtIneq` space. -/
theorem isOneTight_univ [Ineq X] [IsExtIneq X] : (univ X).IsOneTight :=
  fun x hx _ _ ↦ False.elim (mem_compl_iff.mp hx (mem_univ x))

/-- Constructively, if `≠_X` is discrete, then every extensional subset of `X` is `1`-tight. -/
theorem isOneTight_of_isDiscreteIneq [Ineq X] [IsExtIneq X] [IsDiscreteIneq X]
    (A : ExtSubset X) : A.IsOneTight :=
  fun x hx a ha ↦ (IsDiscreteIneq.discrete x a).resolve_left (hx a ha)

/-- Under standard Lean axioms, every extensional subset of `X` is `1`-tight iff `≠_X` is
tight. -/
theorem forall_isOneTight_iff_isTightIneq [Ineq X] [IsExtIneq X] :
    (∀ A : ExtSubset X, A.IsOneTight) ↔ IsTightIneq X := by
  constructor
  · intro h; refine ⟨fun {x y} hn ↦ ?_⟩; by_contra hne
    exact hn (h (singleton y) (mem_compl_iff.mpr hne) y (mem_singleton_self y))
  · intro ht A x hx a ha; by_contra hn; exact hx a ha (@IsTightIneq.tight X _ ht x a hn)

/-- Arbitrary indexed unions preserve `1`-tightness. -/
theorem isOneTight_iUnion [Ineq X] [IsExtIneq X] {I : Sort v} {A : I → ExtSubset X}
    (h : ∀ i : I, (A i).IsOneTight) : (iUnion A).IsOneTight := by
  rintro x hx y ⟨i, hyi⟩; exact h i (fun a ha ↦ hx a ⟨i, ha⟩) y hyi

/-- Binary intersections preserve `1`-tightness under standard Lean axioms. -/
theorem IsOneTight.inter [Ineq X] [IsExtIneq X] {A B : ExtSubset X}
    (hA : A.IsOneTight) (hB : B.IsOneTight) : (A.inter B).IsOneTight := by
  intro x hx y ⟨hyA, hyB⟩
  by_cases hxA : x ∈ A
  · exact hB (mem_compl_iff.mpr fun hBmem ↦ mem_compl_iff.mp hx ⟨hxA, hBmem⟩) y hyB
  · exact hA (mem_compl_iff.mpr hxA) y hyA

/-- Every `0`-tight extensional subset is `¬`-stable (`(A^{≠_X})^c ≤ A → A^{c c} ≤ A`). -/
theorem IsZeroTight.isNegStable [Ineq X] [IsExtIneq X] {A : ExtSubset X} (h : A.IsZeroTight) :
    A.IsNegStable := (compl_anti (ineqCompl_le_compl A)).trans h

/-- Every `1`-tight and `¬`-stable extensional subset is `0`-tight. -/
theorem IsOneTight.isZeroTight_of_isNegStable [Ineq X] [IsExtIneq X] {A : ExtSubset X}
    (h1 : A.IsOneTight) (h2 : A.IsNegStable) : A.IsZeroTight := (compl_anti h1).trans h2

/-- Every `≠_X`-stable extensional subset is right-cotight (`(A^c)^{≠_X} ≤ A`). -/
theorem IsIneqStable.isRightCotight [Ineq X] [IsExtIneq X] {A : ExtSubset X}
    (h : A.IsIneqStable) : A.IsRightCotight := (ineqCompl_anti (ineqCompl_le_compl A)).trans h

/-- Under an apartness relation (`IsApartness X`), every `≠_X`-stable extensional subset is
left-cotight (`A ≤ (A^c)^{≠_X}`). -/
theorem IsIneqStable.isLeftCotight [Ineq X] [IsExtIneq X] [IsApartness X] {A : ExtSubset X}
    (h : A.IsIneqStable) : A.IsLeftCotight := by
  intro x hx y hy; by_contra hnxy
  have hy2 : y ∈ A.ineqCompl.ineqCompl := fun z hz ↦
    (IsCotransIneq.cotrans (hz x hx) y).elim (fun hyz ↦ hyz)
      fun hyx ↦ False.elim (hnxy (IsSymmIneq.symm hyx))
  exact mem_compl_iff.mp hy (h hy2)

/-- Every right-cotight and `1`-tight extensional subset is `≠_X`-stable (no symmetry needed). -/
theorem IsRightCotight.isIneqStable_of_isOneTight [Ineq X] [IsExtIneq X] {A : ExtSubset X}
    (hr : A.IsRightCotight) (h1 : A.IsOneTight) : A.IsIneqStable := (ineqCompl_anti h1).trans hr

/-- Under a symmetric extensional inequality, every `1`-tight extensional subset is left-cotight. -/
theorem IsOneTight.isLeftCotight [Ineq X] [IsExtIneq X] [IsSymmIneq X] {A : ExtSubset X}
    (h1 : A.IsOneTight) : A.IsLeftCotight := (le_ineqCompl_ineqCompl A).trans (ineqCompl_anti h1)

/-- Open ball `[d_x < ε] := {y : X | dist x y < ε}` of a metric space `(X, d)` as an extensional
subset with respect to `metricIneq X`. -/
def metricOpenBall {X : Type u} [MetricSpace X] (x : X) (ε : ℝ) :
    @ExtSubset X (metricIneq X).toSetoid :=
  @ExtSubset.mk X (metricIneq X).toSetoid {y : X | dist x y < ε} (fun {_ _} hxy hy ↦ hxy ▸ hy)

theorem metricOpenBall_def {X : Type u} [MetricSpace X] (x : X) (ε : ℝ) (y : X) :
    y ∈ (metricOpenBall x ε : Set X) ↔ dist x y < ε := Iff.rfl

/-- Every open metric ball `{y : X | dist x y < ε}` in a metric space `(X, d)` is `1`-tight with
respect to `metricIneq X`. -/
theorem isOneTight_metricOpenBall {X : Type u} [MetricSpace X] (x : X) (ε : ℝ) :
    @ExtSubset.IsOneTight X (metricIneq X) (isExtIneq_metricIneq X) (metricOpenBall x ε) := by
  let _ : Ineq X := metricIneq X
  let _ : IsExtIneq X := isExtIneq_metricIneq X
  intro z hz y hy
  have hge : ε ≤ dist x z := le_of_not_gt fun hlt ↦ hz z hlt rfl
  have hlt : dist x y < ε := hy
  have htri : dist x z ≤ dist x y + dist z y := by simpa [dist_comm y z] using dist_triangle x y z
  change 0 < dist z y; linarith

/-- Open ball `{y : ℝ | dist x y < ε}` on `ℝ` as an extensional subset under `Real.instIneq`. -/
def realOpenBall (x ε : ℝ) : ExtSubset ℝ := metricOpenBall x ε

@[simp, grind =] theorem mem_realOpenBall_iff {x ε y : ℝ} : y ∈ realOpenBall x ε ↔ dist x y < ε :=
  metricOpenBall_def x ε y

/-- Every open ball in `ℝ` is `1`-tight under `Real.instIneq`. -/
theorem isOneTight_realOpenBall (x ε : ℝ) : (realOpenBall x ε).IsOneTight :=
  isOneTight_metricOpenBall x ε

end TightAndStable

end ExtSubset

/-- Counterexample without cotransitivity (`IsCotransIneq`): on `Fin 3` with symmetric extensional
inequality `0 ≠ᵢ 1` and `1 ≠ᵢ 0` only, `A = {0}` is `≠_X`-stable yet not left-cotight. -/
theorem not_isIneqStable_imp_isLeftCotight_without_cotrans :
    ∃ (iF : Ineq (Fin 3)) (hExt : @IsExtIneq (Fin 3) iF) (_ : @IsSymmIneq (Fin 3) iF)
      (A : @ExtSubset (Fin 3) iF.toSetoid),
      @ExtSubset.IsIneqStable (Fin 3) iF hExt A ∧
      ¬ @ExtSubset.IsLeftCotight (Fin 3) iF hExt A := by
  let iF : Ineq (Fin 3) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      irrefl_of_equiv := by rintro a b rfl (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h }
  let hExt : @IsExtIneq (Fin 3) iF :=
    @IsExtIneq.mk (Fin 3) iF fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let hSymm : @IsSymmIneq (Fin 3) iF :=
    @IsSymmIneq.mk (Fin 3) iF fun {_ _} h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
      (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)
  let A : @ExtSubset (Fin 3) iF.toSetoid := @ExtSubset.singleton (Fin 3) iF.toSetoid 0
  refine ⟨iF, hExt, hSymm, A, ?_, ?_⟩
  · intro x hx; rcases hx 1 (fun _ hy ↦ Or.inr ⟨rfl, hy⟩) with ⟨hx0, _⟩ | ⟨_, h10⟩
    · exact hx0
    · cases h10
  · intro hleft
    rcases hleft (@ExtSubset.mem_singleton_self (Fin 3) iF.toSetoid 0) 2
      (fun _ ha h2a ↦ by cases (h2a.trans ha)) with ⟨_, h21⟩ | ⟨h01, _⟩
    · cases h21
    · cases h01

/-- Sharpness counterexample without `IsSymmIneq`: on `Bool` with `a ≠ᵢ b :⇔ a = false ∧ b = true`,
`A = {true}` is `1`-tight yet not left-cotight. -/
theorem not_isOneTight_imp_isLeftCotight_without_symm :
    ∃ (iB : Ineq Bool) (hExt : @IsExtIneq Bool iB) (A : @ExtSubset Bool iB.toSetoid),
      @ExtSubset.IsOneTight Bool iB hExt A ∧ ¬ @ExtSubset.IsLeftCotight Bool iB hExt A := by
  let A : @ExtSubset Bool asymBoolIneq.toSetoid :=
    @ExtSubset.singleton Bool asymBoolIneq.toSetoid true
  refine ⟨asymBoolIneq, isExtIneq_asymBool, A, ?_, ?_⟩
  · intro x hx y hy; cases x with
    | false => exact ⟨rfl, hy⟩
    | true =>
      exact False.elim
        (hx true (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true) rfl)
  · intro hleft
    have hcontra : true = false ∧ false = true :=
      hleft (@ExtSubset.mem_singleton_self Bool asymBoolIneq.toSetoid true) false
        (fun _ ha hfa ↦ by cases (hfa.trans ha))
    cases hcontra.1

end Papers.arxiv_2312_17095
