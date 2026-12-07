module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.WithOne.Basic
public import Papers.arxiv_2304_07290.ApartnessQuotients

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive Semigroups with Apartness, Co-congruences, and Co-ordered Semigroups

This module formalizes Section 3.2.1–3.2.3 of Mitrović, Hounkonnou, and Catarino,
*Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`). Every theorem
and lemma is proved constructively using `{propext, Quot.sound}` only via `@[constructive_zf]`.

## Main declarations

* `IsApartSemigroup`, `IsApartSemigroup.ofSemigroup`: semigroups with apartness and classical lift.
* `IsSetoidHom`, `IsSEHom`, `IsSEEmbedding`, `IsApartEmbedding`, `IsApartIso`: semigroup morphisms.
* `seMapMul`, `instMulSEMap`, `thm_ch_msa_evid`: `SEMap X X apX apX` as an apartness semigroup.
* `withOneSetoid`, `withOneApart`, `withOneApart_isApartness`, `withOneApart_isApartSemigroup`,
  `withOne_coe_isApartEmbedding`, `cayleyApartLeft`, `cayleyApartMap`, `thm_ch_msa_Cayley`:
  adjoining `1` and constructive Cayley's theorem.
* `IsCoLeftCompat`, `IsCoRightCompat`, `IsCoCompat`, `lemma_ch_msa_lrc`: co-compatibility.
* `IsCocongruence`, `IsSetoidCongruence`, `quotientMul`, `setoidQuotMul`, `coequivQuotMul`,
  `setoidKerMul`, `thm_ch_msa_sap2`, `thm_ch_msa_cmrth22`, `thm_ch_msa_cmrth22_eq`,
  `thm_ch_msa_cmrth3`, `thm_ch_msa_basicfactor1_repaired`, `thm_ch_msa_basicfactor1_eq_repaired`:
  co-congruences, quotients, and the First and repaired Second Apartness Isomorphism Theorems.

## Source correspondence

* §3.2.1 (lines 1676–1781; App. 3441–3494): `IsApartSemigroup`, morphism
  predicates, `thm_ch_msa_evid`, `withOne*`, `thm_ch_msa_Cayley`.
* §3.2.2 (lines 1784–1819; App. 3496–3509): `IsCo*Compat`, `lemma_ch_msa_lrc`.
* §3.2.3 (lines 1823–1905; App. 3511–3580): `IsCocongruence`, `IsSetoidCongruence`,
  `thm_ch_msa_sap2`, `thm_ch_msa_cmrth22`, `thm_ch_msa_cmrth3`, `thm_ch_msa_basicfactor1_repaired`.

## Formalization Notes

* `thm_ch_msa_basicfactor1_repaired`: repairs Theorem 24 `(i)` with `IsSetoidHom f` (and
  extensional `*` on `T`) and `(ii)` with `cokerRel apT f ⊆ κ`.
* Choice-free quotient lifts for general `[sT : Setoid T]` (`thm_ch_msa_cmrth22`,
  `thm_ch_msa_basicfactor1_repaired`) lift via `cmrth2Lift` and `basicfactorLift` into
  `Quotient sT` (canonically apartness-isomorphic to `(T, sT, apT)` via
  `setoidQuot_mk_isApartIso`), avoiding `Classical.choice`; direct `T`-valued `*_eq` counterparts
  are provided for `eqSetoid T`.
-/

public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Section 3.2.1: Semigroups with Apartness, Morphisms, `SEMap`, and Cayley's Theorem -/

section ApartSemigroupDef

/-- A semigroup with apartness `(S, ≈, #, ·)` is a set with apartness equipped with an
extensional, associative (up to `≈`), and strongly extensional multiplication. -/
class IsApartSemigroup (S : Type*) [Setoid S] [Mul S] (ap : SetRel S S) : Prop
    extends IsApartness ap where
  /-- Multiplication respects Bishop equality `≈` in both arguments. -/
  mul_ext : ∀ ⦃a a' b b' : S⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b'
  /-- Multiplication is associative up to Bishop equality `≈`. -/
  mul_assoc : ∀ a b c : S, (a * b) * c ≈ a * (b * c)
  /-- Axiom (S): `(a * x, b * y) ∈ ap → (a, b) ∈ ap ∨ (x, y) ∈ ap`. -/
  mul_se : ∀ ⦃a b x y : S⦄, (a * x, b * y) ∈ ap → (a, b) ∈ ap ∨ (x, y) ∈ ap

/-- Equivalence characterization of `IsApartSemigroup`. -/
@[constructive_zf] theorem isApartSemigroup_iff {S : Type*} [Setoid S] [Mul S] {ap : SetRel S S} :
    IsApartSemigroup S ap ↔ IsApartness ap ∧
      (∀ ⦃a a' b b' : S⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b') ∧
      (∀ a b c : S, (a * b) * c ≈ a * (b * c)) ∧
      (∀ ⦃a b x y : S⦄, (a * x, b * y) ∈ ap → (a, b) ∈ ap ∨ (x, y) ∈ ap) :=
  ⟨fun h ↦ ⟨h.toIsApartness, h.mul_ext, h.mul_assoc, h.mul_se⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ { toIsApartness := h₁, mul_ext := h₂, mul_assoc := h₃, mul_se := h₄ }⟩

/-- Left extensionality of multiplication in a semigroup with apartness. -/
@[constructive_zf] theorem IsApartSemigroup.mul_ext_left {S : Type*} [Setoid S] [Mul S]
    {ap : SetRel S S} ⦃a a' : S⦄ (ha : a ≈ a') (b : S) [IsApartSemigroup S ap] :
    a * b ≈ a' * b :=
  IsApartSemigroup.mul_ext ap ha (Setoid.refl b)

/-- Right extensionality of multiplication in a semigroup with apartness. -/
@[constructive_zf] theorem IsApartSemigroup.mul_ext_right {S : Type*} [Setoid S] [Mul S]
    {ap : SetRel S S} (a : S) ⦃b b' : S⦄ (hb : b ≈ b') [IsApartSemigroup S ap] :
    a * b ≈ a * b' :=
  IsApartSemigroup.mul_ext ap (Setoid.refl a) hb

/-- Left strong extensionality of multiplication in a semigroup with apartness. -/
@[constructive_zf] theorem IsApartSemigroup.mul_se_left {S : Type*} [Setoid S] [Mul S]
    {ap : SetRel S S} ⦃a x y : S⦄ (h : (a * x, a * y) ∈ ap) [IsApartSemigroup S ap] :
    (x, y) ∈ ap :=
  (IsApartSemigroup.mul_se h).elim (fun haa ↦ False.elim (IsApartness.irrefl a haa)) id

/-- Right strong extensionality of multiplication in a semigroup with apartness. -/
@[constructive_zf] theorem IsApartSemigroup.mul_se_right {S : Type*} [Setoid S] [Mul S]
    {ap : SetRel S S} ⦃a b x : S⦄ (h : (a * x, b * x) ∈ ap) [IsApartSemigroup S ap] :
    (a, b) ∈ ap :=
  (IsApartSemigroup.mul_se h).elim id fun hxx ↦ False.elim (IsApartness.irrefl x hxx)

/-- A classical `Semigroup` equipped with a strongly extensional apartness relation on
`eqSetoid S` forms a semigroup with apartness. -/
@[constructive_zf] theorem IsApartSemigroup.ofSemigroup {S : Type*} [Semigroup S] (ap : SetRel S S)
    (hap : @IsApartness S (eqSetoid S) ap)
    (hse : ∀ ⦃a b x y : S⦄, (a * x, b * y) ∈ ap → (a, b) ∈ ap ∨ (x, y) ∈ ap) :
    @IsApartSemigroup S (eqSetoid S) _ ap :=
  let _ : Setoid S := eqSetoid S
  { toIsApartness := hap, mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
    mul_assoc := Semigroup.mul_assoc, mul_se := hse }

end ApartSemigroupDef

section Morphisms

/-- A setoid homomorphism `f : S → T` is an extensional map preserving multiplication up to `≈`.
-/
@[expose]
def IsSetoidHom {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T] (f : S → T) : Prop :=
  IsExtMap f ∧ ∀ x y : S, f (x * y) ≈ f x * f y

@[constructive_zf] theorem isSetoidHom_def {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (f : S → T) : IsSetoidHom f = (IsExtMap f ∧ ∀ x y : S, f (x * y) ≈ f x * f y) := rfl

@[constructive_zf, simp, grind =] theorem isSetoidHom_iff {S T : Type*} [Setoid S] [Setoid T]
    [Mul S] [Mul T] {f : S → T} :
    IsSetoidHom f ↔ IsExtMap f ∧ ∀ x y : S, f (x * y) ≈ f x * f y := Iff.rfl

/-- An se-homomorphism `f : S → T` is a strongly extensional map preserving multiplication up to
`≈`. -/
@[expose]
def IsSEHom {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsSEMap apS apT f ∧ ∀ x y : S, f (x * y) ≈ f x * f y

@[constructive_zf] theorem isSEHom_def {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsSEHom apS apT f = (IsSEMap apS apT f ∧ ∀ x y : S, f (x * y) ≈ f x * f y) := rfl

@[constructive_zf, simp, grind =] theorem isSEHom_iff {S T : Type*} [Setoid S] [Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsSEHom apS apT f ↔ IsSEMap apS apT f ∧ ∀ x y : S, f (x * y) ≈ f x * f y := Iff.rfl

/-- An se-embedding is a setoid-injective se-homomorphism. -/
@[expose]
def IsSEEmbedding {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsSEHom apS apT f ∧ IsSetoidInj f

@[constructive_zf] theorem isSEEmbedding_def {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsSEEmbedding apS apT f = (IsSEHom apS apT f ∧ IsSetoidInj f) := rfl

@[constructive_zf, simp, grind =] theorem isSEEmbedding_iff {S T : Type*} [Setoid S] [Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsSEEmbedding apS apT f ↔ IsSEHom apS apT f ∧ IsSetoidInj f := Iff.rfl

/-- An apartness embedding is an a-injective se-embedding. -/
@[expose]
def IsApartEmbedding {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsSEEmbedding apS apT f ∧ IsAInjective apS apT f

@[constructive_zf] theorem isApartEmbedding_def {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsApartEmbedding apS apT f = (IsSEEmbedding apS apT f ∧ IsAInjective apS apT f) := rfl

@[constructive_zf, simp, grind =] theorem isApartEmbedding_iff {S T : Type*} [Setoid S] [Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsApartEmbedding apS apT f ↔ IsSEEmbedding apS apT f ∧ IsAInjective apS apT f := Iff.rfl

/-- An apartness isomorphism is an apartness bijection preserving multiplication up to `≈`. -/
@[expose]
def IsApartIso {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsApartBij apS apT f ∧ ∀ x y : S, f (x * y) ≈ f x * f y

@[constructive_zf] theorem isApartIso_def {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsApartIso apS apT f = (IsApartBij apS apT f ∧ ∀ x y : S, f (x * y) ≈ f x * f y) := rfl

@[constructive_zf, simp, grind =] theorem isApartIso_iff {S T : Type*} [Setoid S] [Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsApartIso apS apT f ↔ IsApartBij apS apT f ∧ ∀ x y : S, f (x * y) ≈ f x * f y := Iff.rfl

section MorphismLemmas

variable {S T U : Type*} [Setoid S] [Setoid T] [Setoid U] [Mul S] [Mul T] [Mul U]
  {apS : SetRel S S} {apT : SetRel T T} {apU : SetRel U U}

/-- Every se-homomorphism is a setoid homomorphism. -/
@[constructive_zf] theorem IsSEHom.isSetoidHom {f : S → T} (hf : IsSEHom apS apT f) :
    IsSetoidHom f := ⟨hf.1.1, hf.2⟩

/-- The identity map is a setoid homomorphism. -/
@[constructive_zf] theorem isSetoidHom_id : IsSetoidHom (id : S → S) :=
  ⟨isExtMap_id, fun _ _ ↦ Setoid.refl _⟩

/-- Composition of setoid homomorphisms is a setoid homomorphism. -/
@[constructive_zf] theorem IsSetoidHom.comp {g : T → U} {f : S → T}
    (hg : IsSetoidHom g) (hf : IsSetoidHom f) : IsSetoidHom (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ Setoid.trans (hg.1 (hf.2 x y)) (hg.2 (f x) (f y))⟩

/-- The identity map is an se-homomorphism. -/
@[constructive_zf] theorem isSEHom_id : IsSEHom apS apS (id : S → S) :=
  ⟨isSEMap_id, fun _ _ ↦ Setoid.refl _⟩

/-- Composition of se-homomorphisms is an se-homomorphism. -/
@[constructive_zf] theorem IsSEHom.comp {g : T → U} {f : S → T}
    (hg : IsSEHom apT apU g) (hf : IsSEHom apS apT f) : IsSEHom apS apU (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ Setoid.trans (hg.1.1 (hf.2 x y)) (hg.2 (f x) (f y))⟩

/-- Every se-embedding is an se-injection. -/
@[constructive_zf] theorem IsSEEmbedding.isSEInj {f : S → T} (hf : IsSEEmbedding apS apT f) :
    IsSEInj apS apT f := ⟨hf.1.1, hf.2⟩

/-- The identity map is an se-embedding. -/
@[constructive_zf] theorem isSEEmbedding_id : IsSEEmbedding apS apS (id : S → S) :=
  ⟨isSEHom_id, fun _ _ h ↦ h⟩

/-- Composition of se-embeddings is an se-embedding. -/
@[constructive_zf] theorem IsSEEmbedding.comp {g : T → U} {f : S → T}
    (hg : IsSEEmbedding apT apU g) (hf : IsSEEmbedding apS apT f) : IsSEEmbedding apS apU (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun _ _ h ↦ hf.2 (hg.2 h)⟩

/-- The identity map is an apartness embedding. -/
@[constructive_zf] theorem isApartEmbedding_id : IsApartEmbedding apS apS (id : S → S) :=
  ⟨isSEEmbedding_id, fun _ _ h ↦ h⟩

/-- Composition of apartness embeddings is an apartness embedding. -/
@[constructive_zf] theorem IsApartEmbedding.comp {g : T → U} {f : S → T}
    (hg : IsApartEmbedding apT apU g) (hf : IsApartEmbedding apS apT f) :
    IsApartEmbedding apS apU (g ∘ f) := ⟨hg.1.comp hf.1, fun _ _ h ↦ hg.2 (hf.2 h)⟩

/-- Every apartness isomorphism is an apartness embedding. -/
@[constructive_zf] theorem IsApartIso.isApartEmbedding {f : S → T} (hf : IsApartIso apS apT f) :
    IsApartEmbedding apS apT f := ⟨⟨⟨hf.1.2.1, hf.2⟩, hf.1.2.2.1⟩, hf.1.1⟩

/-- Every apartness isomorphism is an se-homomorphism. -/
@[constructive_zf] theorem IsApartIso.isSEHom {f : S → T} (hf : IsApartIso apS apT f) :
    IsSEHom apS apT f := hf.isApartEmbedding.1.1

/-- The identity map is an apartness isomorphism. -/
@[constructive_zf] theorem isApartIso_id : IsApartIso apS apS (id : S → S) :=
  ⟨⟨fun _ _ h ↦ h, isSEMap_id, fun _ _ h ↦ h, fun x ↦ ⟨x, Setoid.refl x⟩⟩, fun _ _ ↦ Setoid.refl _⟩

/-- Composition of apartness isomorphisms is an apartness isomorphism. -/
@[constructive_zf] theorem IsApartIso.comp {g : T → U} {f : S → T}
    (hg : IsApartIso apT apU g) (hf : IsApartIso apS apT f) : IsApartIso apS apU (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ Setoid.trans (hg.1.2.1.1 (hf.2 x y)) (hg.2 (f x) (f y))⟩

end MorphismLemmas

end Morphisms

section SEMapSemigroup

/-- Explicit multiplication by composition on `SEMap X X apX apX`. -/
@[expose, instance_reducible]
def seMapMul (X : Type*) [Setoid X] (apX : SetRel X X) : Mul (SEMap X X apX apX) :=
  ⟨fun f g ↦ f.comp g⟩

/-- Scoped `Mul` instance on `SEMap X X apX apX` inside `Papers.arxiv_2304_07290`. -/
scoped instance instMulSEMap (X : Type*) [Setoid X] (apX : SetRel X X) :
    Mul (SEMap X X apX apX) :=
  seMapMul X apX

@[constructive_zf]
theorem seMapMul_def (X : Type*) [Setoid X] (apX : SetRel X X) :
    seMapMul X apX = ⟨fun f g ↦ f.comp g⟩ := rfl

@[constructive_zf, simp]
theorem seMapMul_apply {X : Type*} [Setoid X] {apX : SetRel X X}
    (f g : SEMap X X apX apX) (x : X) : (f * g) x = f (g x) := rfl

/-- Theorem `ch-msa-evid`: for any set with apartness `(X, ≈, apX)`, the strongly extensional
self-maps `SEMap X X apX apX` form a semigroup with apartness under composition. -/
@[constructive_zf]
theorem thm_ch_msa_evid {X : Type*} [Setoid X] (apX : SetRel X X) [IsApartness apX] :
    @IsApartSemigroup (SEMap X X apX apX) (seMapSetoid X apX)
      (seMapMul X apX) (seMapApart X apX) := by
  let _ : Setoid (SEMap X X apX apX) := seMapSetoid X apX
  let _ : Mul (SEMap X X apX apX) := seMapMul X apX
  refine
    { toIsApartness := thm_ch_msa_thm1_2 apX
      mul_ext := fun f _ _ _ hf hg x ↦ Setoid.trans (f.ext_equiv (hg x)) (hf _)
      mul_assoc := fun f g h x ↦ Setoid.refl (f (g (h x)))
      mul_se := ?_ }
  intro f g h w ⟨x, hx⟩
  rcases IsApartness.cotrans (y := f (w x)) hx with h₁ | h₂
  · exact Or.inr ⟨x, f.se h₁⟩
  · exact Or.inl ⟨w x, h₂⟩

end SEMapSemigroup

section CayleyTheorem

universe u

/-- Bishop equivalence relation `=_1` on `WithOne S`: `1 ≈ 1`, `↑a ≈ ↑b ↔ a ≈ b`, and `False`
between `1` and `↑a`. -/
@[expose, instance_reducible]
def withOneSetoid (S : Type*) [Setoid S] : Setoid (WithOne S) where
  r x y := WithOne.recOneCoe (WithOne.recOneCoe True fun _ ↦ False)
    (fun a ↦ WithOne.recOneCoe False fun b ↦ a ≈ b) x y
  iseqv :=
    { refl := fun x ↦ by cases x with | one => trivial | coe _ => exact Setoid.refl _
      symm := fun {x y} h ↦ by
        cases x <;> cases y <;> first | exact h | exact Setoid.symm h
      trans := fun {x y z} h₁ h₂ ↦ by
        cases x <;> cases y <;> cases z <;> first
          | exact h₁ | exact False.elim h₁ | exact False.elim h₂ | exact Setoid.trans h₁ h₂ }

@[constructive_zf]
theorem withOneSetoid_def (S : Type*) [Setoid S] (x y : WithOne S) :
    (withOneSetoid S).r x y = WithOne.recOneCoe (WithOne.recOneCoe True fun _ ↦ False)
      (fun a ↦ WithOne.recOneCoe False fun b ↦ a ≈ b) x y := rfl

@[constructive_zf]
theorem withOneSetoid_one_one (S : Type*) [Setoid S] :
    (withOneSetoid S).r (1 : WithOne S) 1 := trivial

@[constructive_zf, simp]
theorem withOneSetoid_coe_coe (S : Type*) [Setoid S] (a b : S) :
    (withOneSetoid S).r (a : WithOne S) (b : WithOne S) ↔ a ≈ b := Iff.rfl

@[constructive_zf, simp]
theorem not_withOneSetoid_one_coe (S : Type*) [Setoid S] (b : S) :
    ¬ (withOneSetoid S).r (1 : WithOne S) (b : WithOne S) := fun h ↦ h

@[constructive_zf, simp]
theorem not_withOneSetoid_coe_one (S : Type*) [Setoid S] (a : S) :
    ¬ (withOneSetoid S).r (a : WithOne S) (1 : WithOne S) := fun h ↦ h

/-- Apartness relation `#_1` on `WithOne S`: extends `ap` on embedded elements, puts `1` apart
from every `↑a`, and keeps `¬ (1, 1) ∈ withOneApart ap`. -/
@[expose]
def withOneApart {S : Type*} (ap : SetRel S S) : SetRel (WithOne S) (WithOne S) :=
  {p | WithOne.recOneCoe (WithOne.recOneCoe False fun _ ↦ True)
    (fun a ↦ WithOne.recOneCoe True fun b ↦ (a, b) ∈ ap) p.1 p.2}

@[constructive_zf]
theorem withOneApart_def {S : Type*} (ap : SetRel S S) :
    withOneApart ap = {p | WithOne.recOneCoe (WithOne.recOneCoe False fun _ ↦ True)
      (fun a ↦ WithOne.recOneCoe True fun b ↦ (a, b) ∈ ap) p.1 p.2} := rfl

@[constructive_zf, simp]
theorem not_mem_withOneApart_one_one {S : Type*} (ap : SetRel S S) :
    ((1 : WithOne S), (1 : WithOne S)) ∉ withOneApart ap := fun h ↦ h

@[constructive_zf, simp]
theorem mem_withOneApart_one_coe {S : Type*} (ap : SetRel S S) (b : S) :
    ((1 : WithOne S), (b : WithOne S)) ∈ withOneApart ap := trivial

@[constructive_zf, simp]
theorem mem_withOneApart_coe_one {S : Type*} (ap : SetRel S S) (a : S) :
    ((a : WithOne S), (1 : WithOne S)) ∈ withOneApart ap := trivial

@[constructive_zf, simp]
theorem mem_withOneApart_coe_coe {S : Type*} (ap : SetRel S S) (a b : S) :
    ((a : WithOne S), (b : WithOne S)) ∈ withOneApart ap ↔ (a, b) ∈ ap := Iff.rfl

/-- `(WithOne S, withOneSetoid S, withOneApart ap)` is a set with apartness. -/
@[constructive_zf]
theorem withOneApart_isApartness {S : Type*} [Setoid S] (ap : SetRel S S) [IsApartness ap] :
    @IsApartness (WithOne S) (withOneSetoid S) (withOneApart ap) := by
  let _ : Setoid (WithOne S) := withOneSetoid S
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_, fun x y z hxz ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
  · cases x with
    | one => exact hx
    | coe a => exact IsApartness.irrefl a hx
  · cases x <;> cases y <;> first | exact hxy | exact IsApartness.symm (ap := ap) hxy
  · cases x with
    | one =>
      cases z with
      | one => exact False.elim hxz
      | coe _ => cases y <;> first | exact Or.inl trivial | exact Or.inr trivial
    | coe _ =>
      cases z with
      | one => cases y <;> first | exact Or.inl trivial | exact Or.inr trivial
      | coe _ =>
        cases y with
        | one => exact Or.inl trivial
        | coe b => exact IsApartness.cotrans (ap := ap) (y := b) hxz
  · cases y <;> cases z <;> cases x <;> first
      | exact hxy | exact False.elim hyz | exact IsApartness.ext_right (ap := ap) hxy hyz

/-- `(WithOne S, withOneSetoid S, WithOne.instMul, withOneApart ap)` is a semigroup with
apartness whenever `(S, ≈, ·, ap)` is a semigroup with apartness. -/
@[constructive_zf]
theorem withOneApart_isApartSemigroup {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S)
    [hS : IsApartSemigroup S ap] :
    @IsApartSemigroup (WithOne S) (withOneSetoid S) _ (withOneApart ap) := by
  let _ : Setoid (WithOne S) := withOneSetoid S
  refine
    { toIsApartness := withOneApart_isApartness ap
      mul_ext := fun a a' b b' ha hb ↦ ?_
      mul_assoc := fun a b c ↦ ?_
      mul_se := fun a b x y h ↦ ?_ }
  · cases a <;> cases a' <;> first
      | exact False.elim ha | simpa only [one_mul] using hb
      | cases b <;> cases b' <;> first
          | exact False.elim hb | simpa only [mul_one] using ha | exact hS.mul_ext ha hb
  · cases a <;> cases b <;> cases c <;>
      first | (simp only [one_mul, mul_one]; exact Setoid.refl _) | exact hS.mul_assoc _ _ _
  · cases a <;> cases b <;> first
      | (simp only [one_mul] at h; exact Or.inr h) | exact Or.inl trivial
      | cases x <;> cases y <;> first
          | (simp only [mul_one] at h; exact Or.inl h) | exact Or.inr trivial | exact hS.mul_se h

/-- The canonical inclusion `(↑· : S → WithOne S)` is an apartness embedding into
`(WithOne S, withOneSetoid S, withOneApart ap)`. -/
@[constructive_zf]
theorem withOne_coe_isApartEmbedding {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S) :
    @IsApartEmbedding S (WithOne S) _ (withOneSetoid S) _ _ ap (withOneApart ap)
      (WithOne.coe : S → WithOne S) :=
  let _ : Setoid (WithOne S) := withOneSetoid S
  ⟨⟨⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ ↦ Setoid.refl _⟩, fun _ _ h ↦ h⟩,
   fun _ _ h ↦ h⟩

/-- Left translation `x ↦ a * x` on `WithOne S` as a bundled strongly extensional self-map. -/
@[expose]
def cayleyApartLeft {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S) [IsApartSemigroup S ap]
    (a : WithOne S) :
    @SEMap (WithOne S) (WithOne S) (withOneSetoid S) (withOneSetoid S)
      (withOneApart ap) (withOneApart ap) :=
  let _ : Setoid (WithOne S) := withOneSetoid S
  have hW : @IsApartSemigroup (WithOne S) (withOneSetoid S) _ (withOneApart ap) :=
    withOneApart_isApartSemigroup ap
  { toFun := fun x ↦ a * x
    ext' := fun _ _ hxy ↦ hW.mul_ext (Setoid.refl a) hxy
    se' := fun _ _ hxy ↦ hW.mul_se_left hxy }

@[constructive_zf]
theorem cayleyApartLeft_def {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] (a : WithOne S) :
    (cayleyApartLeft ap a : WithOne S → WithOne S) = fun x ↦ a * x := rfl

@[constructive_zf, simp]
theorem cayleyApartLeft_apply {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] (a x : WithOne S) : cayleyApartLeft ap a x = a * x := rfl

/-- Left translation on `WithOne S` is an apartness embedding into `SEMap` self-maps on
`WithOne S`. -/
@[constructive_zf]
theorem cayleyApartLeft_isApartEmbedding {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] :
    @IsApartEmbedding (WithOne S)
      (@SEMap (WithOne S) (WithOne S) (withOneSetoid S) (withOneSetoid S)
        (withOneApart ap) (withOneApart ap))
      (withOneSetoid S) (@seMapSetoid (WithOne S) (withOneSetoid S) (withOneApart ap))
      _ (@seMapMul (WithOne S) (withOneSetoid S) (withOneApart ap))
      (withOneApart ap) (@seMapApart (WithOne S) (withOneSetoid S) (withOneApart ap))
      (cayleyApartLeft ap) := by
  let _ : Setoid (WithOne S) := withOneSetoid S
  have hW : @IsApartSemigroup (WithOne S) (withOneSetoid S) _ (withOneApart ap) :=
    withOneApart_isApartSemigroup ap
  exact ⟨⟨⟨⟨fun _ _ hab x ↦ hW.mul_ext hab (Setoid.refl x), fun _ _ ⟨_, hx⟩ ↦ hW.mul_se_right hx⟩,
    fun a b x ↦ hW.mul_assoc a b x⟩,
    fun _ _ h ↦ by simpa only [cayleyApartLeft_apply, mul_one] using h 1⟩,
    fun _ _ hab ↦ ⟨1, by simpa only [cayleyApartLeft_apply, mul_one] using hab⟩⟩

/-- The canonical Cayley map `S → SEMap (WithOne S) (WithOne S) (withOneApart ap) (withOneApart ap)`
sending `a : S` to left multiplication by `(a : WithOne S)`. -/
@[expose]
def cayleyApartMap (S : Type*) [Setoid S] [Mul S] (ap : SetRel S S) [IsApartSemigroup S ap] :
    S → @SEMap (WithOne S) (WithOne S) (withOneSetoid S) (withOneSetoid S)
      (withOneApart ap) (withOneApart ap) :=
  fun a : S ↦ cayleyApartLeft ap (a : WithOne S)

@[constructive_zf]
theorem cayleyApartMap_def (S : Type*) [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] :
    cayleyApartMap S ap = fun a : S ↦ cayleyApartLeft ap (a : WithOne S) := rfl

@[constructive_zf, simp]
theorem cayleyApartMap_apply (S : Type*) [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] (a : S) (x : WithOne S) :
    cayleyApartMap S ap a x = (a : WithOne S) * x := rfl

/-- Theorem `ch-msa-Cayley` (Constructive Cayley's theorem for semigroups with apartness):
`cayleyApartMap S ap` is an apartness embedding (hence also an se-embedding) of `S` into the
semigroup with apartness of strongly extensional self-maps on `WithOne S`. -/
@[constructive_zf]
theorem thm_ch_msa_Cayley {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] :
    @IsApartEmbedding S
      (@SEMap (WithOne S) (WithOne S) (withOneSetoid S) (withOneSetoid S)
        (withOneApart ap) (withOneApart ap))
      _ (@seMapSetoid (WithOne S) (withOneSetoid S) (withOneApart ap))
      _ (@seMapMul (WithOne S) (withOneSetoid S) (withOneApart ap))
      ap (@seMapApart (WithOne S) (withOneSetoid S) (withOneApart ap))
      (cayleyApartMap S ap) :=
  @IsApartEmbedding.comp S (WithOne S)
    (@SEMap (WithOne S) (WithOne S) (withOneSetoid S) (withOneSetoid S)
      (withOneApart ap) (withOneApart ap))
    _ (withOneSetoid S) (@seMapSetoid (WithOne S) (withOneSetoid S) (withOneApart ap))
    _ _ (@seMapMul (WithOne S) (withOneSetoid S) (withOneApart ap))
    ap (withOneApart ap) (@seMapApart (WithOne S) (withOneSetoid S) (withOneApart ap))
    (cayleyApartLeft ap) (WithOne.coe : S → WithOne S)
    (cayleyApartLeft_isApartEmbedding ap) (withOne_coe_isApartEmbedding ap)

/-- Corollary: `cayleyApartMap S ap` is an se-embedding into `SEMap` self-maps on `WithOne S`.
-/
@[constructive_zf]
theorem cayleyApartMap_isSEEmbedding {S : Type*} [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] :
    @IsSEEmbedding S
      (@SEMap (WithOne S) (WithOne S) (withOneSetoid S) (withOneSetoid S)
        (withOneApart ap) (withOneApart ap))
      _ (@seMapSetoid (WithOne S) (withOneSetoid S) (withOneApart ap))
      _ (@seMapMul (WithOne S) (withOneSetoid S) (withOneApart ap))
      ap (@seMapApart (WithOne S) (withOneSetoid S) (withOneApart ap))
      (cayleyApartMap S ap) := (thm_ch_msa_Cayley ap).1

/-- Existential formulation of Theorem `ch-msa-Cayley`: every semigroup with apartness `S`
se-embeds (and apartness-embeds) into `SEMap X X apX apX` for a set with apartness `X`. -/
@[constructive_zf]
theorem thm_ch_msa_Cayley_exists {S : Type u} [Setoid S] [Mul S] (ap : SetRel S S)
    [IsApartSemigroup S ap] :
    ∃ (X : Type u) (sX : Setoid X) (apX : SetRel X X) (_ : @IsApartness X sX apX)
      (φ : S → @SEMap X X sX sX apX apX),
      @IsApartEmbedding S (@SEMap X X sX sX apX apX) _ (@seMapSetoid X sX apX)
        _ (@seMapMul X sX apX) ap (@seMapApart X sX apX) φ :=
  ⟨WithOne S, withOneSetoid S, withOneApart ap, withOneApart_isApartness ap,
   cayleyApartMap S ap, thm_ch_msa_Cayley ap⟩

end CayleyTheorem

/-! ### Section 3.2.2: Co-compatibility on Semigroups with Apartness -/

section CoCompatibility

variable {S : Type*} [Mul S]

/-- Left co-compatibility of a relation `τ : SetRel S S`: `(z * x, z * y) ∈ τ → (x, y) ∈ τ`. -/
@[expose]
def IsCoLeftCompat (τ : SetRel S S) : Prop :=
  ∀ ⦃x y z : S⦄, (z * x, z * y) ∈ τ → (x, y) ∈ τ

@[constructive_zf] theorem isCoLeftCompat_def (τ : SetRel S S) :
    IsCoLeftCompat τ = ∀ ⦃x y z : S⦄, (z * x, z * y) ∈ τ → (x, y) ∈ τ := rfl

@[constructive_zf, simp, grind =] theorem isCoLeftCompat_iff {τ : SetRel S S} :
    IsCoLeftCompat τ ↔ ∀ ⦃x y z : S⦄, (z * x, z * y) ∈ τ → (x, y) ∈ τ := Iff.rfl

/-- Right co-compatibility of a relation `τ : SetRel S S`: `(x * z, y * z) ∈ τ → (x, y) ∈ τ`. -/
@[expose]
def IsCoRightCompat (τ : SetRel S S) : Prop :=
  ∀ ⦃x y z : S⦄, (x * z, y * z) ∈ τ → (x, y) ∈ τ

@[constructive_zf] theorem isCoRightCompat_def (τ : SetRel S S) :
    IsCoRightCompat τ = ∀ ⦃x y z : S⦄, (x * z, y * z) ∈ τ → (x, y) ∈ τ := rfl

@[constructive_zf, simp, grind =] theorem isCoRightCompat_iff {τ : SetRel S S} :
    IsCoRightCompat τ ↔ ∀ ⦃x y z : S⦄, (x * z, y * z) ∈ τ → (x, y) ∈ τ := Iff.rfl

/-- Two-sided co-compatibility of a relation `τ : SetRel S S`:
`(x * z, y * t) ∈ τ → (x, y) ∈ τ ∨ (z, t) ∈ τ`. -/
@[expose]
def IsCoCompat (τ : SetRel S S) : Prop :=
  ∀ ⦃x y z t : S⦄, (x * z, y * t) ∈ τ → (x, y) ∈ τ ∨ (z, t) ∈ τ

@[constructive_zf] theorem isCoCompat_def (τ : SetRel S S) :
    IsCoCompat τ = ∀ ⦃x y z t : S⦄, (x * z, y * t) ∈ τ → (x, y) ∈ τ ∨ (z, t) ∈ τ := rfl

@[constructive_zf, simp, grind =] theorem isCoCompat_iff {τ : SetRel S S} :
    IsCoCompat τ ↔ ∀ ⦃x y z t : S⦄, (x * z, y * t) ∈ τ → (x, y) ∈ τ ∨ (z, t) ∈ τ := Iff.rfl

/-- Co-compatibility is preserved under taking the inverse relation `τ.inv`. -/
@[constructive_zf] theorem isCoCompat_inv {τ : SetRel S S} (h : IsCoCompat τ) :
    IsCoCompat τ.inv := fun _ _ _ _ hxy ↦ h hxy

/-- Co-compatibility is preserved under binary union. -/
@[constructive_zf] theorem isCoCompat_union {τ σ : SetRel S S} (hτ : IsCoCompat τ)
    (hσ : IsCoCompat σ) : IsCoCompat (τ ∪ σ) := fun _ _ _ _ h ↦
  h.elim (fun ht ↦ (hτ ht).imp Or.inl Or.inl) (fun hs ↦ (hσ hs).imp Or.inr Or.inr)

/-- Every irreflexive co-compatible relation is left co-compatible. -/
@[constructive_zf] theorem isCoLeftCompat_of_isCoCompat {τ : SetRel S S} (hirr : τ.IsIrrefl)
    (h : IsCoCompat τ) : IsCoLeftCompat τ := fun _ _ z hxy ↦
  (h hxy).elim (fun hzz ↦ False.elim (hirr.irrefl z hzz)) id

/-- Every irreflexive co-compatible relation is right co-compatible. -/
@[constructive_zf] theorem isCoRightCompat_of_isCoCompat {τ : SetRel S S} (hirr : τ.IsIrrefl)
    (h : IsCoCompat τ) : IsCoRightCompat τ := fun _ _ z hxy ↦
  (h hxy).elim id fun hzz ↦ False.elim (hirr.irrefl z hzz)

/-- Every co-transitive relation that is both left and right co-compatible is co-compatible. -/
@[constructive_zf] theorem isCoCompat_of_left_right {τ : SetRel S S} (hcot : IsCotrans τ)
    (hl : IsCoLeftCompat τ) (hr : IsCoRightCompat τ) : IsCoCompat τ := fun _ y z _ hxy ↦
  (hcot (z := y * z) hxy).elim (fun h₁ ↦ Or.inl (hr h₁)) (fun h₂ ↦ Or.inr (hl h₂))

end CoCompatibility

/-- Lemma `ch-msa-lrc`: a co-quasiorder `τ` on a semigroup with apartness `S` is co-compatible if
and only if it is both left and right co-compatible. -/
@[constructive_zf] theorem lemma_ch_msa_lrc {S : Type*} [Setoid S] [Mul S] {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) [IsApartness ap] :
    IsCoCompat τ ↔ IsCoLeftCompat τ ∧ IsCoRightCompat τ :=
  ⟨fun h ↦ ⟨isCoLeftCompat_of_isCoCompat hτ.irrefl h, isCoRightCompat_of_isCoCompat hτ.irrefl h⟩,
   fun ⟨hl, hr⟩ ↦ isCoCompat_of_left_right hτ.cotrans hl hr⟩

/-! ### Section 3.2.3: Co-congruences & Apartness Isomorphism Theorems for Semigroups -/

section CocongruenceAndQuotients

/-- A co-congruence on `(S, ≈, ·, ap)` is a co-compatible co-equivalence. -/
@[expose]
def IsCocongruence {S : Type*} [Mul S] (ap κ : SetRel S S) : Prop :=
  IsCoequiv ap κ ∧ IsCoCompat κ

@[constructive_zf]
theorem isCocongruence_def {S : Type*} [Mul S] (ap κ : SetRel S S) :
    IsCocongruence ap κ = (IsCoequiv ap κ ∧ IsCoCompat κ) := rfl

@[constructive_zf, simp, grind =]
theorem isCocongruence_iff {S : Type*} [Mul S] {ap κ : SetRel S S} :
    IsCocongruence ap κ ↔ IsCoequiv ap κ ∧ IsCoCompat κ := Iff.rfl

/-- A setoid congruence `ε` on `(S, ≈, ·)` is a `Setoid` extending `≈` and compatible with
multiplication. -/
@[expose]
def IsSetoidCongruence {S : Type*} [sS : Setoid S] [Mul S] (ε : Setoid S) : Prop :=
  (∀ ⦃x y : S⦄, sS.r x y → ε.r x y) ∧ ∀ ⦃w x y z : S⦄, ε.r w x → ε.r y z → ε.r (w * y) (x * z)

@[constructive_zf]
theorem isSetoidCongruence_def {S : Type*} [sS : Setoid S] [Mul S] (ε : Setoid S) :
    @IsSetoidCongruence S sS _ ε =
      ((∀ ⦃x y : S⦄, sS.r x y → ε.r x y) ∧
        ∀ ⦃w x y z : S⦄, ε.r w x → ε.r y z → ε.r (w * y) (x * z)) := rfl

@[constructive_zf, simp, grind =]
theorem isSetoidCongruence_iff {S : Type*} [sS : Setoid S] [Mul S] {ε : Setoid S} :
    @IsSetoidCongruence S sS _ ε ↔
      (∀ ⦃x y : S⦄, sS.r x y → ε.r x y) ∧
        ∀ ⦃w x y z : S⦄, ε.r w x → ε.r y z → ε.r (w * y) (x * z) :=
  Iff.rfl

/-- Explicit multiplication on `Quotient ε` induced by a multiplicatively compatible `Setoid S`.
-/
@[expose, instance_reducible]
def quotientMul {S : Type*} [Mul S] (ε : Setoid S)
    (hmul : ∀ ⦃w x y z : S⦄, ε w x → ε y z → ε (w * y) (x * z)) : Mul (Quotient ε) where
  mul := Quotient.lift₂ (s₁ := ε) (s₂ := ε) (fun x y ↦ Quotient.mk ε (x * y))
    fun _ _ _ _ hw hx ↦ Quotient.sound (hmul hw hx)

@[constructive_zf]
theorem quotientMul_def {S : Type*} [Mul S] (ε : Setoid S)
    (hmul : ∀ ⦃w x y z : S⦄, ε w x → ε y z → ε (w * y) (x * z)) (q₁ q₂ : Quotient ε) :
    (quotientMul ε hmul).mul q₁ q₂ = Quotient.lift₂ (s₁ := ε) (s₂ := ε)
      (fun x y ↦ Quotient.mk ε (x * y)) (fun _ _ _ _ hw hx ↦ Quotient.sound (hmul hw hx))
      q₁ q₂ := rfl

@[constructive_zf, simp]
theorem quotientMul_mk {S : Type*} [Mul S] (ε : Setoid S)
    (hmul : ∀ ⦃w x y z : S⦄, ε w x → ε y z → ε (w * y) (x * z)) (x y : S) :
    (quotientMul ε hmul).mul (Quotient.mk ε x) (Quotient.mk ε y) = Quotient.mk ε (x * y) := rfl

/-- Explicit multiplication on `Quotient ‹Setoid T›` induced by extensional multiplication on `T`.
-/
@[expose, instance_reducible]
def setoidQuotMul {T : Type*} [sT : Setoid T] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b') : Mul (Quotient sT) :=
  quotientMul sT ht

@[constructive_zf]
theorem setoidQuotMul_def {T : Type*} [sT : Setoid T] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b') :
    setoidQuotMul ht = quotientMul sT ht := rfl

@[constructive_zf, simp]
theorem setoidQuotMul_mk {T : Type*} [sT : Setoid T] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b') (x y : T) :
    (setoidQuotMul ht).mul (Quotient.mk sT x) (Quotient.mk sT y) = Quotient.mk sT (x * y) := rfl

/-- `(Quotient sT, eqSetoid _, setoidQuotMul _, setoidQuotApart apT)` is a semigroup with
apartness whenever `(T, sT, ·, apT)` is a semigroup with apartness. -/
@[constructive_zf]
theorem setoidQuotApart_isApartSemigroup {T : Type*} [sT : Setoid T] [Mul T] (apT : SetRel T T)
    [hT : IsApartSemigroup T apT] :
    @IsApartSemigroup (Quotient sT) (eqSetoid _)
      (setoidQuotMul (IsApartSemigroup.mul_ext apT)) (setoidQuotApart apT) := by
  let _ : Setoid (Quotient sT) := eqSetoid (Quotient sT)
  let _ : Mul (Quotient sT) := setoidQuotMul (IsApartSemigroup.mul_ext apT)
  refine
    { toIsApartness := setoidQuotApart_isApartness apT
      mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
      mul_assoc := ?_
      mul_se := ?_ }
  · intro q₁ q₂ q₃
    obtain ⟨a, rfl⟩ := q₁.exists_rep; obtain ⟨b, rfl⟩ := q₂.exists_rep
    obtain ⟨c, rfl⟩ := q₃.exists_rep; exact Quotient.sound (hT.mul_assoc a b c)
  · intro q₁ q₂ q₃ q₄ h
    obtain ⟨_, rfl⟩ := q₁.exists_rep; obtain ⟨_, rfl⟩ := q₂.exists_rep
    obtain ⟨_, rfl⟩ := q₃.exists_rep; obtain ⟨_, rfl⟩ := q₄.exists_rep; exact hT.mul_se h

/-- The canonical projection `Quotient.mk sT` onto `Quotient sT` is an apartness isomorphism. -/
@[constructive_zf]
theorem setoidQuot_mk_isApartIso {T : Type*} [sT : Setoid T] [Mul T] (apT : SetRel T T)
    [IsApartSemigroup T apT] :
    @IsApartIso T (Quotient sT) sT (eqSetoid _) _
      (setoidQuotMul (IsApartSemigroup.mul_ext apT)) apT (setoidQuotApart apT) (Quotient.mk sT) :=
  ⟨setoidQuot_mk_isApartBij apT, fun _ _ ↦ rfl⟩

end CocongruenceAndQuotients

section TheoremSap2

variable {S : Type*} [sS : Setoid S] [Mul S] (ap : SetRel S S) {κ : SetRel S S}

/-- For a co-congruence `κ`, `(coequivSetoid ap hκ.1).r` (i.e., `κᶜ`) is compatible with
multiplication on `S`. -/
@[constructive_zf]
theorem coequiv_compl_compat [IsApartness ap] (hκ : IsCocongruence ap κ) :
    ∀ ⦃w x y z : S⦄, (coequivSetoid ap hκ.1).r w x → (coequivSetoid ap hκ.1).r y z →
      (coequivSetoid ap hκ.1).r (w * y) (x * z) := fun _ _ _ _ hwx hyz hmem ↦
  (hκ.2 hmem).elim hwx hyz

/-- For a co-congruence `κ`, `coequivSetoid ap hκ.1` is a `Setoid` congruence on `(S, ≈, ·)`. -/
@[constructive_zf]
theorem coequivSetoid_isSetoidCongruence [IsApartness ap] (hκ : IsCocongruence ap κ) :
    IsSetoidCongruence (coequivSetoid ap hκ.1) :=
  ⟨fun _ _ hxy ↦ hκ.1.1.setoid_le_compl hxy, coequiv_compl_compat ap hκ⟩

/-- Multiplication on `Quotient (coequivSetoid ap hκ.1)` induced by a co-congruence `κ`. -/
@[expose, instance_reducible]
def coequivQuotMul [IsApartness ap] (hκ : IsCocongruence ap κ) :
    Mul (Quotient (coequivSetoid ap hκ.1)) :=
  quotientMul (coequivSetoid ap hκ.1) (coequiv_compl_compat ap hκ)

@[constructive_zf]
theorem coequivQuotMul_def [IsApartness ap] (hκ : IsCocongruence ap κ) :
    coequivQuotMul ap hκ = quotientMul (coequivSetoid ap hκ.1) (coequiv_compl_compat ap hκ) :=
  rfl

@[constructive_zf, simp]
theorem coequivQuotMul_mk [IsApartness ap] (hκ : IsCocongruence ap κ) (x y : S) :
    (coequivQuotMul ap hκ).mul (Quotient.mk (coequivSetoid ap hκ.1) x)
        (Quotient.mk (coequivSetoid ap hκ.1) y) =
      Quotient.mk (coequivSetoid ap hκ.1) (x * y) := rfl

/-- The quotient of a semigroup with apartness by a co-congruence `κ` is a semigroup with
apartness. -/
@[constructive_zf]
theorem coequivQuotApart_isApartSemigroup [hS : IsApartSemigroup S ap] (hκ : IsCocongruence ap κ) :
    @IsApartSemigroup (Quotient (coequivSetoid ap hκ.1)) (eqSetoid _)
      (coequivQuotMul ap hκ) (coequivQuotApart ap hκ.1) := by
  let _ : Setoid (Quotient (coequivSetoid ap hκ.1)) := eqSetoid _
  let _ : Mul (Quotient (coequivSetoid ap hκ.1)) := coequivQuotMul ap hκ
  refine
    { toIsApartness := coequivQuotApart_isApartness ap hκ.1
      mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
      mul_assoc := ?_
      mul_se := ?_ }
  · intro q₁ q₂ q₃
    obtain ⟨a, rfl⟩ := q₁.exists_rep; obtain ⟨b, rfl⟩ := q₂.exists_rep
    obtain ⟨c, rfl⟩ := q₃.exists_rep
    exact Quotient.sound (hκ.1.1.setoid_le_compl (hS.mul_assoc a b c))
  · intro q₁ q₂ q₃ q₄ h
    obtain ⟨_, rfl⟩ := q₁.exists_rep; obtain ⟨_, rfl⟩ := q₂.exists_rep
    obtain ⟨_, rfl⟩ := q₃.exists_rep; obtain ⟨_, rfl⟩ := q₄.exists_rep; exact hκ.2 h

/-- The canonical projection `Quotient.mk (coequivSetoid ap hκ.1)` is an se-homomorphism onto
`Quotient (coequivSetoid ap hκ.1)`. -/
@[constructive_zf]
theorem coequivQuot_mk_isSEHom [IsApartness ap] (hκ : IsCocongruence ap κ) :
    @IsSEHom S (Quotient (coequivSetoid ap hκ.1)) _ (eqSetoid _) _ (coequivQuotMul ap hκ)
      ap (coequivQuotApart ap hκ.1) (Quotient.mk (coequivSetoid ap hκ.1)) :=
  ⟨(coequivQuot_mk_isSESurj ap hκ.1).1, fun _ _ ↦ rfl⟩

/-- Theorem `ch-msa-sap2`: if `κ` is a co-congruence on a semigroup with apartness `S`, then
`(S / κᶜ, =, #, ·)` is a semigroup with apartness and `Quotient.mk (coequivSetoid ap hκ.1)` is a
surjective se-homomorphism. -/
@[constructive_zf]
theorem thm_ch_msa_sap2 [IsApartSemigroup S ap] (hκ : IsCocongruence ap κ) :
    @IsApartSemigroup (Quotient (coequivSetoid ap hκ.1)) (eqSetoid _)
        (coequivQuotMul ap hκ) (coequivQuotApart ap hκ.1) ∧
      (∀ a b : S, Quotient.mk (coequivSetoid ap hκ.1) a =
          Quotient.mk (coequivSetoid ap hκ.1) b ↔
        (a, b) ∈ apartCompl (prodApart ap ap) κ) ∧
      (∀ a b : S, (Quotient.mk (coequivSetoid ap hκ.1) a,
          Quotient.mk (coequivSetoid ap hκ.1) b) ∈
        coequivQuotApart ap hκ.1 ↔ (a, b) ∈ κ) ∧
      (∀ a b : S, (coequivQuotMul ap hκ).mul (Quotient.mk (coequivSetoid ap hκ.1) a)
          (Quotient.mk (coequivSetoid ap hκ.1) b) =
          Quotient.mk (coequivSetoid ap hκ.1) (a * b)) ∧
      (@IsSEHom S (Quotient (coequivSetoid ap hκ.1)) _ (eqSetoid _) _ (coequivQuotMul ap hκ)
          ap (coequivQuotApart ap hκ.1) (Quotient.mk (coequivSetoid ap hκ.1)) ∧
        Function.Surjective (Quotient.mk (coequivSetoid ap hκ.1))) :=
  ⟨coequivQuotApart_isApartSemigroup ap hκ, coequivQuot_mk_eq_iff_apartCompl ap hκ.1,
   fun a b ↦ mem_coequivQuotApart_mk ap hκ.1 a b, fun _ _ ↦ rfl,
   ⟨coequivQuot_mk_isSEHom ap hκ, Quotient.mk_surjective⟩⟩

end TheoremSap2

section FirstIsoSemigroup

/-- Multiplicative compatibility of `setoidKer f` when `f` preserves multiplication up to `≈`
and multiplication on `T` is extensional. -/
@[constructive_zf]
theorem setoidKer_mul_compat {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    (f : S → T) (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) :
    ∀ ⦃w x y z : S⦄, (setoidKer f).r w x → (setoidKer f).r y z →
      (setoidKer f).r (w * y) (x * z) := fun w x y z hwx hyz ↦
  sT.trans (hmul w y) (sT.trans (ht hwx hyz) (sT.symm (hmul x z)))

/-- `setoidKer f` is a `Setoid` congruence on `S` when `f` is a setoid homomorphism into `T`
with extensional multiplication. -/
@[constructive_zf]
theorem setoidKer_isSetoidCongruence {S T : Type*} [sS : Setoid S] [Setoid T] [Mul S] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    {f : S → T} (hf : IsSetoidHom f) : @IsSetoidCongruence S sS _ (setoidKer f) :=
  ⟨fun _ _ hxy ↦ hf.1 hxy, setoidKer_mul_compat ht f hf.2⟩

/-- Multiplication on `Quotient (setoidKer f)` induced by a homomorphism `f : S → T`. -/
@[expose, instance_reducible]
def setoidKerMul {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    (f : S → T) (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) : Mul (Quotient (setoidKer f)) :=
  quotientMul (setoidKer f) (setoidKer_mul_compat ht f hmul)

@[constructive_zf]
theorem setoidKerMul_def {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    (f : S → T) (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) :
    setoidKerMul ht f hmul = quotientMul (setoidKer f) (setoidKer_mul_compat ht f hmul) := rfl

@[constructive_zf, simp]
theorem setoidKerMul_mk {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    (f : S → T) (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) (x y : S) :
    (setoidKerMul ht f hmul).mul (Quotient.mk (setoidKer f) x) (Quotient.mk (setoidKer f) y) =
      Quotient.mk (setoidKer f) (x * y) := rfl

/-- Multiplication on `Quotient (setoidKer f)` when `[Setoid T]` is `eqSetoid T`. -/
@[expose, instance_reducible]
def setoidKerMulEq {S T : Type*} [Mul S] [Mul T]
    (f : S → T) (hmul : ∀ x y : S, f (x * y) = f x * f y) :
    Mul (Quotient (setoidKer (sT := eqSetoid T) f)) :=
  setoidKerMul (sT := eqSetoid T) (fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb) f hmul

@[constructive_zf]
theorem setoidKerMulEq_def {S T : Type*} [Mul S] [Mul T]
    (f : S → T) (hmul : ∀ x y : S, f (x * y) = f x * f y) :
    setoidKerMulEq f hmul = setoidKerMul (sT := eqSetoid T)
      (fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb) f hmul := rfl

@[constructive_zf, simp]
theorem setoidKerMulEq_mk {S T : Type*} [Mul S] [Mul T]
    (f : S → T) (hmul : ∀ x y : S, f (x * y) = f x * f y) (x y : S) :
    (setoidKerMulEq f hmul).mul (Quotient.mk (setoidKer (sT := eqSetoid T) f) x)
        (Quotient.mk (setoidKer (sT := eqSetoid T) f) y) =
      Quotient.mk (setoidKer (sT := eqSetoid T) f) (x * y) := rfl

/-- For an se-homomorphism `f : S → T` into a semigroup with apartness `T`, `cokerRel apT f`
is a co-congruence on `S`. -/
@[constructive_zf]
theorem cokerRel_isCocongruence {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} (hf : IsSEHom apS apT f)
    [hT : IsApartSemigroup T apT] : IsCocongruence apS (cokerRel apT f) :=
  ⟨cokerRel_isCoequiv hf.1, fun a b x y h ↦
    hT.mul_se (IsApartness.ext (mem_cokerRel_iff.mp h) (hf.2 a x) (hf.2 b y))⟩

/-- `(Quotient (setoidKer f), eqSetoid _, setoidKerMul ..., cokerQuotApart apT f)` is a
semigroup with apartness whenever `f` is an se-homomorphism between semigroups with apartness.
-/
@[constructive_zf]
theorem cokerQuotApart_isApartSemigroup {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) [hS : IsApartSemigroup S apS]
    [hT : IsApartSemigroup T apT] {f : S → T} (hf : IsSEHom apS apT f) :
    @IsApartSemigroup (Quotient (setoidKer f)) (eqSetoid _)
      (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2) (cokerQuotApart apT f) := by
  let _ : Setoid (Quotient (setoidKer f)) := eqSetoid _
  let _ : Mul (Quotient (setoidKer f)) := setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2
  refine
    { toIsApartness := cokerQuotApart_isApartness apT f
      mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
      mul_assoc := ?_
      mul_se := ?_ }
  · intro q₁ q₂ q₃
    obtain ⟨a, rfl⟩ := q₁.exists_rep; obtain ⟨b, rfl⟩ := q₂.exists_rep
    obtain ⟨c, rfl⟩ := q₃.exists_rep; exact Quotient.sound (hf.1.1 (hS.mul_assoc a b c))
  · intro q₁ q₂ q₃ q₄ h
    obtain ⟨_, rfl⟩ := q₁.exists_rep; obtain ⟨_, rfl⟩ := q₂.exists_rep
    obtain ⟨_, rfl⟩ := q₃.exists_rep; obtain ⟨_, rfl⟩ := q₄.exists_rep
    exact (cokerRel_isCocongruence hf).2 h

/-- For an se-homomorphism `f : S → T` into a semigroup with apartness `T`, the projection
`Quotient.mk (setoidKer f)` is an se-homomorphism. -/
@[constructive_zf]
theorem setoidKer_mk_isSEHom {S T : Type*} [Setoid S] [Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartSemigroup T apT]
    {f : S → T} (hf : IsSEHom apS apT f) :
    @IsSEHom S (Quotient (setoidKer f)) _ (eqSetoid _) _
      (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
      apS (cokerQuotApart apT f) (Quotient.mk (setoidKer f)) :=
  ⟨(setoidKer_mk_isSESurj apT hf.1).1, fun _ _ ↦ rfl⟩

/-- `cmrth2Lift f` is an apartness embedding into `(Quotient sT, eqSetoid _, setoidQuotMul _,
setoidQuotApart apT)`. -/
@[constructive_zf]
theorem cmrth2Lift_isApartEmbedding {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (apT : SetRel T T) [IsApartSemigroup T apT]
    {f : S → T} (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) :
    @IsApartEmbedding (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (setoidKerMul ht f hmul) (setoidQuotMul (IsApartSemigroup.mul_ext apT))
      (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) := by
  refine ⟨⟨⟨(cmrth2Lift_isSEInj apT f).1, fun q₁ q₂ ↦ ?_⟩, (cmrth2Lift_isSEInj apT f).2⟩,
    cmrth2Lift_isAInjective apT f⟩
  obtain ⟨x, rfl⟩ := q₁.exists_rep; obtain ⟨y, rfl⟩ := q₂.exists_rep
  exact Quotient.sound (hmul x y)

/-- If `f` is setoid-surjective, `cmrth2Lift f` is an apartness isomorphism onto
`(Quotient sT, eqSetoid _, setoidQuotMul _, setoidQuotApart apT)`. -/
@[constructive_zf]
theorem cmrth2Lift_isApartIso {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (apT : SetRel T T) [IsApartSemigroup T apT]
    {f : S → T} (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) (hsurj : IsSetoidSurj f) :
    @IsApartIso (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
      (setoidKerMul ht f hmul) (setoidQuotMul (IsApartSemigroup.mul_ext apT))
      (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) := by
  refine ⟨cmrth2Lift_isApartBij apT hsurj, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := q₁.exists_rep; obtain ⟨y, rfl⟩ := q₂.exists_rep
  exact Quotient.sound (hmul x y)

/-- Theorem `ch-msa-cmrth22` (First Apartness Isomorphism Theorem for semigroups with apartness):
for an se-homomorphism `f : S → T` between semigroups with apartness, gives `(i)` `cokerRel apT f`
is a co-congruence, `(ii)` association and complement inclusion of `ker`, `(iii)` the quotient
semigroup with apartness `S / ker f`, `(iv)` apartness embedding and factorization of
`cmrth2Lift f`, and `(v)` apartness isomorphism under `IsSetoidSurj f`. -/
@[constructive_zf]
theorem thm_ch_msa_cmrth22 {S T : Type*} [Setoid S] [sT : Setoid T] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartSemigroup S apS] [IsApartSemigroup T apT]
    {f : S → T} (hf : IsSEHom apS apT f) :
    IsCocongruence apS (cokerRel apT f) ∧
      (IsAssociated (cokerRel apT f) {p | f p.1 ≈ f p.2} ∧
        {p : S × S | f p.1 ≈ f p.2} ⊆ (cokerRel apT f)ᶜ) ∧
      (DefinesApartnessOn (setoidKer f) (cokerQuotApart apT f) (cokerRel apT f) ∧
        @IsApartSemigroup (Quotient (setoidKer f)) (eqSetoid _)
          (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2) (cokerQuotApart apT f)) ∧
      (@IsApartEmbedding (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
          (setoidQuotMul (IsApartSemigroup.mul_ext apT))
          (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f) ∧
        Quotient.mk sT ∘ f = cmrth2Lift f ∘ Quotient.mk (setoidKer f) ∧
        @IsSEHom S (Quotient (setoidKer f)) _ (eqSetoid _) _
          (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
          apS (cokerQuotApart apT f) (Quotient.mk (setoidKer f)) ∧
        Function.Surjective (Quotient.mk (setoidKer f))) ∧
      (IsSetoidSurj f →
        @IsApartIso (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
          (setoidQuotMul (IsApartSemigroup.mul_ext apT))
          (cokerQuotApart apT f) (setoidQuotApart apT) (cmrth2Lift f)) :=
  ⟨cokerRel_isCocongruence hf, ⟨cokerRel_isAssociated_ker apT f, ker_subset_cokerRel_compl apT f⟩,
   ⟨cokerQuotApart_definesApartnessOn apT f, cokerQuotApart_isApartSemigroup apS apT hf⟩,
   ⟨cmrth2Lift_isApartEmbedding apT (IsApartSemigroup.mul_ext apT) hf.2,
    (cmrth2Lift_comp_mk f).symm, setoidKer_mk_isSEHom apS apT hf, Quotient.mk_surjective⟩,
   fun hsurj ↦ cmrth2Lift_isApartIso apT (IsApartSemigroup.mul_ext apT) hf.2 hsurj⟩

/-- `cmrth2LiftEq f` is an apartness embedding into `(T, eqSetoid T, apT)`. -/
@[constructive_zf]
theorem cmrth2LiftEq_isApartEmbedding {S T : Type*} [Mul S] [Mul T] (apT : SetRel T T)
    (ht : @IsApartSemigroup T (eqSetoid T) _ apT)
    {f : S → T} (hmul : ∀ x y : S, f (x * y) = f x * f y) :
    @IsApartEmbedding (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
      (setoidKerMulEq f hmul) _ (@cokerQuotApart S T (eqSetoid T) apT ht.toIsApartness f)
      apT (cmrth2LiftEq f) := by
  let _ : Setoid T := eqSetoid T
  refine ⟨⟨⟨(cmrth2LiftEq_isSEInj apT ht.toIsApartness f).1, fun q₁ q₂ ↦ ?_⟩,
      (cmrth2LiftEq_isSEInj apT ht.toIsApartness f).2⟩,
    cmrth2LiftEq_isAInjective apT ht.toIsApartness f⟩
  obtain ⟨x, rfl⟩ := q₁.exists_rep; obtain ⟨y, rfl⟩ := q₂.exists_rep; exact hmul x y

/-- If `f : S → T` is surjective, `cmrth2LiftEq f` is an apartness isomorphism onto
`(T, eqSetoid T, apT)`. -/
@[constructive_zf]
theorem cmrth2LiftEq_isApartIso {S T : Type*} [Mul S] [Mul T] (apT : SetRel T T)
    (ht : @IsApartSemigroup T (eqSetoid T) _ apT)
    {f : S → T} (hmul : ∀ x y : S, f (x * y) = f x * f y) (hsurj : Function.Surjective f) :
    @IsApartIso (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
      (setoidKerMulEq f hmul) _ (@cokerQuotApart S T (eqSetoid T) apT ht.toIsApartness f)
      apT (cmrth2LiftEq f) := by
  let _ : Setoid T := eqSetoid T
  refine ⟨cmrth2LiftEq_isApartBij apT ht.toIsApartness hsurj, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := q₁.exists_rep; obtain ⟨y, rfl⟩ := q₂.exists_rep; exact hmul x y

/-- Specialization of Theorem `ch-msa-cmrth22` to `(T, eqSetoid T)` using `cmrth2LiftEq`. -/
@[constructive_zf]
theorem thm_ch_msa_cmrth22_eq {S T : Type*} [Setoid S] [Mul S] [Mul T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartSemigroup S apS]
    (ht : @IsApartSemigroup T (eqSetoid T) _ apT) {f : S → T}
    (hf : @IsSEHom S T _ (eqSetoid T) _ _ apS apT f) :
    @IsApartSemigroup (Quotient (setoidKer (sT := eqSetoid T) f)) (eqSetoid _)
        (setoidKerMulEq f hf.2) (@cokerQuotApart S T (eqSetoid T) apT ht.toIsApartness f) ∧
      @IsApartEmbedding (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
        (setoidKerMulEq f hf.2) _ (@cokerQuotApart S T (eqSetoid T) apT ht.toIsApartness f)
        apT (cmrth2LiftEq f) ∧
      f = cmrth2LiftEq f ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) ∧
      (@IsSEHom S (Quotient (setoidKer (sT := eqSetoid T) f)) _ (eqSetoid _) _
          (setoidKerMulEq f hf.2) apS (@cokerQuotApart S T (eqSetoid T) apT ht.toIsApartness f)
          (Quotient.mk (setoidKer (sT := eqSetoid T) f)) ∧
        Function.Surjective (Quotient.mk (setoidKer (sT := eqSetoid T) f))) ∧
      (Function.Surjective f →
        @IsApartIso (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
          (setoidKerMulEq f hf.2) _ (@cokerQuotApart S T (eqSetoid T) apT ht.toIsApartness f)
          apT (cmrth2LiftEq f)) :=
  ⟨@cokerQuotApart_isApartSemigroup S T _ (eqSetoid T) _ _ apS apT _ ht f hf,
   cmrth2LiftEq_isApartEmbedding apT ht hf.2, (cmrth2LiftEq_comp_mk f).symm,
   ⟨@setoidKer_mk_isSEHom S T _ (eqSetoid T) _ _ apS apT ht f hf, Quotient.mk_surjective⟩,
   fun hsurj ↦ cmrth2LiftEq_isApartIso apT ht hf.2 hsurj⟩

end FirstIsoSemigroup

section Cmrth3AndSecondIso

/-- When `ε` is a `Setoid` congruence and `κ` is a co-congruence disjoint from `ε`,
`(Quotient ε, eqSetoid _, quotientMul ε hε.2, bhmApart ε κ hκ.1.1.2 hdisj)` is a semigroup with
apartness. -/
@[constructive_zf]
theorem bhmApart_isApartSemigroup {S : Type*} [sS : Setoid S] [Mul S] (ap : SetRel S S)
    [hS : @IsApartSemigroup S sS _ ap] (ε : Setoid S) (hε : @IsSetoidCongruence S sS _ ε)
    {κ : SetRel S S} (hκ : @IsCocongruence S _ ap κ)
    (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) :
    @IsApartSemigroup (Quotient ε) (eqSetoid _) (quotientMul ε hε.2)
      (bhmApart ε κ hκ.1.1.2 hdisj) := by
  let _ : Setoid (Quotient ε) := eqSetoid (Quotient ε)
  let _ : Mul (Quotient ε) := quotientMul ε hε.2
  refine
    { toIsApartness := bhmApart_isApartness ε κ hκ.1.2 hκ.1.1.2 hdisj
      mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
      mul_assoc := ?_
      mul_se := ?_ }
  · intro q₁ q₂ q₃
    obtain ⟨a, rfl⟩ := q₁.exists_rep; obtain ⟨b, rfl⟩ := q₂.exists_rep
    obtain ⟨c, rfl⟩ := q₃.exists_rep; exact Quotient.sound (hε.1 (hS.mul_assoc a b c))
  · intro q₁ q₂ q₃ q₄ h
    obtain ⟨_, rfl⟩ := q₁.exists_rep; obtain ⟨_, rfl⟩ := q₂.exists_rep
    obtain ⟨_, rfl⟩ := q₃.exists_rep; obtain ⟨_, rfl⟩ := q₄.exists_rep; exact hκ.2 h

/-- Theorem `ch-msa-cmrth3` (i): for a `Setoid` congruence `ε` and a co-congruence `κ` on a
semigroup with apartness `S`, `κ` defines an apartness making `Quotient ε` a semigroup with
apartness if and only if `ε` and `κ` are disjoint. -/
@[constructive_zf]
theorem thm_ch_msa_cmrth3_i {S : Type*} [sS : Setoid S] [Mul S] (ap : SetRel S S)
    [hS : @IsApartSemigroup S sS _ ap] (ε : Setoid S) (hε : @IsSetoidCongruence S sS _ ε)
    {κ : SetRel S S} (hκ : @IsCocongruence S _ ap κ) :
    (∃ apQ : SetRel (Quotient ε) (Quotient ε), DefinesApartnessOn ε apQ κ ∧
      @IsApartSemigroup (Quotient ε) (eqSetoid _) (quotientMul ε hε.2) apQ) ↔
      ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ :=
  ⟨fun ⟨apQ, hdef, hSem⟩ ↦
    (@thm_ch_msa_BHM_1_i S sS ap hS.toIsApartness ε κ hκ.1).mp ⟨apQ, hdef, hSem.toIsApartness⟩,
   fun hdisj ↦ ⟨bhmApart ε κ hκ.1.1.2 hdisj, bhmApart_definesApartnessOn ε κ hκ.1.1.2 hdisj,
     @bhmApart_isApartSemigroup S sS _ ap hS ε hε κ hκ hdisj⟩⟩

/-- Theorem `ch-msa-cmrth3` (ii): when `ε` is disjoint from `κ`, the quotient map `Quotient.mk ε`
is a surjective se-homomorphism onto `(Quotient ε, eqSetoid _, quotientMul ε hε.2, bhmApart ...)`.
-/
@[constructive_zf]
theorem thm_ch_msa_cmrth3_ii {S : Type*} [sS : Setoid S] [Mul S] {ap : SetRel S S}
    (ε : Setoid S) (hε : @IsSetoidCongruence S sS _ ε) {κ : SetRel S S}
    (hκ : @IsCocongruence S _ ap κ) (hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) :
    @IsSEHom S (Quotient ε) sS (eqSetoid _) _ (quotientMul ε hε.2)
        ap (bhmApart ε κ hκ.1.1.2 hdisj) (Quotient.mk ε) ∧
      Function.Surjective (Quotient.mk ε) :=
  ⟨⟨(@thm_ch_msa_BHM_1_ii S sS ap ε κ hκ.1 hε.1 hdisj).1, fun _ _ ↦ rfl⟩, Quotient.mk_surjective⟩

/-- Theorem `ch-msa-cmrth3`: quotient semigroup apartness characterization for a congruence `ε`
and a co-congruence `κ`, together with the se-epimorphism property of `Quotient.mk ε`. -/
@[constructive_zf]
theorem thm_ch_msa_cmrth3 {S : Type*} [sS : Setoid S] [Mul S] (ap : SetRel S S)
    [hS : @IsApartSemigroup S sS _ ap] (ε : Setoid S) (hε : @IsSetoidCongruence S sS _ ε)
    {κ : SetRel S S} (hκ : @IsCocongruence S _ ap κ) :
    ((∃ apQ : SetRel (Quotient ε) (Quotient ε), DefinesApartnessOn ε apQ κ ∧
      @IsApartSemigroup (Quotient ε) (eqSetoid _) (quotientMul ε hε.2) apQ) ↔
      ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ) ∧
    (∀ hdisj : ∀ ⦃x y : S⦄, ε x y → (x, y) ∉ κ,
      @IsSEHom S (Quotient ε) sS (eqSetoid _) _ (quotientMul ε hε.2)
          ap (bhmApart ε κ hκ.1.1.2 hdisj) (Quotient.mk ε) ∧
        Function.Surjective (Quotient.mk ε)) :=
  ⟨@thm_ch_msa_cmrth3_i S sS _ ap hS ε hε κ hκ,
   fun hdisj ↦ @thm_ch_msa_cmrth3_ii S sS _ ap ε hε κ hκ hdisj⟩

/-- `basicfactorLift f` is an se-homomorphism from `bhmApart (setoidKer f) κ hcot hdisj` to
`setoidQuotApart apT` if and only if `cokerRel apT f ⊆ κ`. -/
@[constructive_zf]
theorem basicfactorLift_isSEHom_iff {S T : Type*} [sT : Setoid T] [Mul S] [Mul T]
    (apT : SetRel T T) [IsApartSemigroup T apT] (f : S → T)
    (hmul : ∀ x y : S, f (x * y) ≈ f x * f y) (κ : SetRel S S)
    (hcot : IsCotrans κ) (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) :
    @IsSEHom (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
        (setoidKerMul (IsApartSemigroup.mul_ext apT) f hmul)
        (setoidQuotMul (IsApartSemigroup.mul_ext apT))
        (bhmApart (setoidKer f) κ hcot hdisj) (setoidQuotApart apT) (basicfactorLift f) ↔
      cokerRel apT f ⊆ κ := by
  refine ⟨fun hse ↦ (basicfactorLift_isSEMap_iff apT f κ hcot hdisj).mp hse.1, fun hsub ↦ ?_⟩
  refine ⟨(basicfactorLift_isSEMap_iff apT f κ hcot hdisj).mpr hsub, fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := q₁.exists_rep; obtain ⟨y, rfl⟩ := q₂.exists_rep
  exact Quotient.sound (hmul x y)

/-- `basicfactorLiftEq f` is an se-homomorphism from `bhmApart (setoidKer f) κ hcot hdisj` to
`(T, eqSetoid T, apT)` if and only if `cokerRel apT f ⊆ κ`. -/
@[constructive_zf]
theorem basicfactorLiftEq_isSEHom_iff {S T : Type*} [Mul S] [Mul T]
    (apT : SetRel T T) (f : S → T) (hmul : ∀ x y : S, f (x * y) = f x * f y) (κ : SetRel S S)
    (hcot : IsCotrans κ) (hdisj : ∀ ⦃x y : S⦄, f x = f y → (x, y) ∉ κ) :
    @IsSEHom (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
        (setoidKerMulEq f hmul) _
        (bhmApart (setoidKer (sT := eqSetoid T) f) κ hcot hdisj) apT (basicfactorLiftEq f) ↔
      cokerRel apT f ⊆ κ := by
  let _ : Setoid T := eqSetoid T
  refine ⟨fun hse ⟨x, y⟩ hxy ↦ hse.1.2 (x := Quotient.mk _ x) (y := Quotient.mk _ y) hxy, ?_⟩
  intro hsub
  refine ⟨⟨fun _ _ h ↦ congrArg (basicfactorLiftEq f) h, fun q₁ q₂ hq ↦ ?_⟩, fun q₁ q₂ ↦ ?_⟩
  · obtain ⟨_, rfl⟩ := q₁.exists_rep; obtain ⟨_, rfl⟩ := q₂.exists_rep; exact hsub hq
  · obtain ⟨x, rfl⟩ := q₁.exists_rep; obtain ⟨y, rfl⟩ := q₂.exists_rep; exact hmul x y

/-- Repaired Theorem `ch-msa-basicfactor1` part `(i)`: when `S` is a semigroup with apartness,
`f : S → T` is a setoid homomorphism into `T` with extensional multiplication, and `κ` is a
co-congruence on `S` disjoint from `setoidKer f`, `Quotient (setoidKer f)` is a semigroup with
apartness and `Quotient.mk (setoidKer f)` is a surjective se-homomorphism. -/
@[constructive_zf]
theorem thm_ch_msa_basicfactor1_i_repaired {S T : Type*} [sS : Setoid S] [sT : Setoid T]
    [Mul S] [Mul T] (apS : SetRel S S) [hS : @IsApartSemigroup S sS _ apS]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    {f : S → T} (hf : IsSetoidHom f) {κ : SetRel S S} (hκ : IsCocongruence apS κ)
    (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) :
    DefinesApartnessOn (setoidKer f) (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) κ ∧
      @IsApartSemigroup (Quotient (setoidKer f)) (eqSetoid _)
        (setoidKerMul ht f hf.2) (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) ∧
      (@IsSEHom S (Quotient (setoidKer f)) sS (eqSetoid _) _ (setoidKerMul ht f hf.2)
          apS (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) (Quotient.mk (setoidKer f)) ∧
        Function.Surjective (Quotient.mk (setoidKer f))) ∧
      (@IsSetoidInj (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (basicfactorLift f) ∧
        basicfactorLift f ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f) := by
  have hcon : @IsSetoidCongruence S sS _ (setoidKer f) := setoidKer_isSetoidCongruence ht hf
  exact ⟨bhmApart_definesApartnessOn (setoidKer f) κ hκ.1.1.2 hdisj,
    @bhmApart_isApartSemigroup S sS _ apS hS (setoidKer f) hcon κ hκ hdisj,
    @thm_ch_msa_cmrth3_ii S sS _ apS (setoidKer f) hcon κ hκ hdisj,
    ⟨basicfactorLift_isSetoidInj f, basicfactorLift_comp_mk f⟩⟩

/-- Repaired Theorem `ch-msa-basicfactor1` part `(ii)`: under `cokerRel apT f ⊆ κ` and
`IsApartSemigroup T apT`, `basicfactorLift f` is an se-homomorphism (and `f` is an
se-homomorphism). -/
@[constructive_zf]
theorem thm_ch_msa_basicfactor1_ii_repaired {S T : Type*} [Setoid S] [sT : Setoid T]
    [Mul S] [Mul T] {apS : SetRel S S} (apT : SetRel T T)
    [IsApartSemigroup T apT]
    {f : S → T} (hf : IsSetoidHom f) {κ : SetRel S S} (hκ : IsCocongruence apS κ)
    (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) (hsub : cokerRel apT f ⊆ κ) :
    @IsSEHom (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
        (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
        (setoidQuotMul (IsApartSemigroup.mul_ext apT))
        (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) (setoidQuotApart apT) (basicfactorLift f) ∧
      IsSEHom apS apT f :=
  ⟨(basicfactorLift_isSEHom_iff apT f hf.2 κ hκ.1.1.2 hdisj).mpr hsub,
   ⟨⟨hf.1, fun _ _ hxy ↦ hκ.1.1.1 (hsub hxy)⟩, hf.2⟩⟩

/-- Repaired Theorem `ch-msa-basicfactor1` (Second Apartness Isomorphism Theorem for semigroups
with apartness): repairs `(i)` with `IsSetoidHom f` (and extensional multiplication on `T`) and
`(ii)` with `cokerRel apT f ⊆ κ`. -/
@[constructive_zf]
theorem thm_ch_msa_basicfactor1_repaired {S T : Type*} [sS : Setoid S] [sT : Setoid T]
    [Mul S] [Mul T] (apS : SetRel S S) [IsApartSemigroup S apS]
    (ht : ∀ ⦃a a' b b' : T⦄, a ≈ a' → b ≈ b' → a * b ≈ a' * b')
    {f : S → T} (hf : IsSetoidHom f) {κ : SetRel S S} (hκ : IsCocongruence apS κ)
    (hdisj : ∀ ⦃x y : S⦄, f x ≈ f y → (x, y) ∉ κ) :
    (DefinesApartnessOn (setoidKer f) (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) κ ∧
        @IsApartSemigroup (Quotient (setoidKer f)) (eqSetoid _)
          (setoidKerMul ht f hf.2) (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) ∧
        (@IsSEHom S (Quotient (setoidKer f)) sS (eqSetoid _) _ (setoidKerMul ht f hf.2)
            apS (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) (Quotient.mk (setoidKer f)) ∧
          Function.Surjective (Quotient.mk (setoidKer f))) ∧
        @IsSetoidInj (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
          (basicfactorLift f) ∧
        basicfactorLift f ∘ Quotient.mk (setoidKer f) = Quotient.mk sT ∘ f) ∧
      (∀ {apT : SetRel T T} [IsApartSemigroup T apT],
        (@IsSEHom (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
            (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
            (setoidQuotMul (IsApartSemigroup.mul_ext apT))
            (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) (setoidQuotApart apT) (basicfactorLift f) ↔
          cokerRel apT f ⊆ κ) ∧
        (cokerRel apT f ⊆ κ →
          @IsSEHom (Quotient (setoidKer f)) (Quotient sT) (eqSetoid _) (eqSetoid _)
              (setoidKerMul (IsApartSemigroup.mul_ext apT) f hf.2)
              (setoidQuotMul (IsApartSemigroup.mul_ext apT))
              (bhmApart (setoidKer f) κ hκ.1.1.2 hdisj) (setoidQuotApart apT)
              (basicfactorLift f) ∧
            IsSEHom apS apT f)) :=
  let hi := thm_ch_msa_basicfactor1_i_repaired apS ht hf hκ hdisj
  ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2⟩, fun {apT} _ ↦
    ⟨basicfactorLift_isSEHom_iff apT f hf.2 κ hκ.1.1.2 hdisj,
     fun hsub ↦ thm_ch_msa_basicfactor1_ii_repaired apT hf hκ hdisj hsub⟩⟩

/-- Specialization of `thm_ch_msa_basicfactor1_repaired` to `(T, eqSetoid T)` using
`basicfactorLiftEq`. -/
@[constructive_zf]
theorem thm_ch_msa_basicfactor1_eq_repaired {S T : Type*} [sS : Setoid S] [Mul S] [Mul T]
    (apS : SetRel S S) [IsApartSemigroup S apS]
    {f : S → T} (hf : @IsSetoidHom S T sS (eqSetoid T) _ _ f)
    {κ : SetRel S S} (hκ : IsCocongruence apS κ)
    (hdisj : ∀ ⦃x y : S⦄, f x = f y → (x, y) ∉ κ) :
    (@IsApartSemigroup (Quotient (setoidKer (sT := eqSetoid T) f)) (eqSetoid _)
          (setoidKerMulEq f hf.2) (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.1.2 hdisj) ∧
        (@IsSEHom S (Quotient (setoidKer (sT := eqSetoid T) f)) sS (eqSetoid _) _
            (setoidKerMulEq f hf.2) apS (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.1.2 hdisj)
            (Quotient.mk (setoidKer (sT := eqSetoid T) f)) ∧
          Function.Surjective (Quotient.mk (setoidKer (sT := eqSetoid T) f))) ∧
        @IsSetoidInj (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
          (basicfactorLiftEq f) ∧
        basicfactorLiftEq f ∘ Quotient.mk (setoidKer (sT := eqSetoid T) f) = f) ∧
      (∀ {apT : SetRel T T},
        (@IsSEHom (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
            (setoidKerMulEq f hf.2) _ (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.1.2 hdisj)
            apT (basicfactorLiftEq f) ↔ cokerRel apT f ⊆ κ) ∧
        (cokerRel apT f ⊆ κ →
          @IsSEHom (Quotient (setoidKer (sT := eqSetoid T) f)) T (eqSetoid _) (eqSetoid T)
              (setoidKerMulEq f hf.2) _ (bhmApart (setoidKer (sT := eqSetoid T) f) κ hκ.1.1.2 hdisj)
              apT (basicfactorLiftEq f) ∧
            @IsSEHom S T sS (eqSetoid T) _ _ apS apT f)) :=
  let hi := @thm_ch_msa_basicfactor1_i_repaired S T sS (eqSetoid T) _ _ apS _
    (fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb) f hf κ hκ hdisj
  ⟨⟨hi.2.1, hi.2.2.1, basicfactorLiftEq_isSetoidInj f, basicfactorLiftEq_comp_mk f⟩,
   fun {apT} ↦ ⟨basicfactorLiftEq_isSEHom_iff apT f hf.2 κ hκ.1.1.2 hdisj, fun hsub ↦
     ⟨(basicfactorLiftEq_isSEHom_iff apT f hf.2 κ hκ.1.1.2 hdisj).mpr hsub,
      ⟨⟨hf.1, fun _ _ hxy ↦ hκ.1.1.1 (hsub hxy)⟩, hf.2⟩⟩⟩⟩

end Cmrth3AndSecondIso

end Papers.arxiv_2304_07290
